/-
Copyright 2026 Tyler Wildberger.
Clean-room Lean 4.36.0 formalization of quadratic-momentum operators in an arbitrary ring `W`
equipped with canonical 2D Weyl generators `(X, Q, P, Z)`, proving the 10-slot normal-ordered
commutator formula and its pure-kernel Bivariate Kronecker certificate bridge.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Dixmier2D.Kronecker
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace Dixmier2D

/-! ## 1. Abstract 2D Weyl Quadruples and Leibniz Derivation Commutators -/

/-- Four elements `(X, Q, P, Z)` in an arbitrary ring `W` satisfying the canonical 2D Weyl
commutation relations (`[P, X] = 1`, `[Z, Q] = 1`, and the four vanishing brackets). -/
structure WeylQuadruple (W : Type*) [Ring W] where
  X : W
  Q : W
  P : W
  Z : W
  hXQ : X * Q = Q * X
  hPZ : P * Z = Z * P
  hPQ : P * Q = Q * P
  hZX : Z * X = X * Z
  hPX : P * X = X * P + 1
  hZQ : Z * Q = Q * Z + 1

section Leibniz

variable {W : Type*} [Ring W] (w : WeylQuadruple W)

theorem commute_P_uEvalRing :
    ∀ r : UPoly, w.P * uEvalRing W w.Q r = uEvalRing W w.Q r * w.P
  | [] => by simp [uEvalRing]
  | c :: cs => by
      simp only [uEvalRing, mul_add, add_mul]
      congr 1
      · exact (Int.cast_commute c w.P).eq.symm
      · rw [← mul_assoc, w.hPQ, mul_assoc, commute_P_uEvalRing cs, mul_assoc]

theorem Z_mul_uEvalRing :
    ∀ r : UPoly,
      w.Z * uEvalRing W w.Q r = uEvalRing W w.Q r * w.Z + uEvalRing W w.Q (uDeriv r)
  | [] => by simp [uEvalRing, uDeriv]
  | c :: cs => by
      simp only [uEvalRing, uDeriv, uEvalRing_uAdd, Int.cast_zero, zero_add]
      have hcz : w.Z * (c : W) = (c : W) * w.Z := (Int.cast_commute c w.Z).eq.symm
      rw [mul_add, hcz, ← mul_assoc w.Z w.Q, w.hZQ, add_mul, one_mul,
        mul_assoc w.Q w.Z, Z_mul_uEvalRing cs]
      noncomm_ring

theorem P_mul_bEvalRing :
    ∀ f : BPoly,
      w.P * bEvalRing W w.X w.Q f =
        bEvalRing W w.X w.Q f * w.P + bEvalRing W w.X w.Q (bDerivX f)
  | [] => by simp [bEvalRing, bDerivX]
  | r :: rs => by
      simp only [bEvalRing, bDerivX, bEvalRing_bAdd, uEvalRing, zero_add]
      rw [mul_add, commute_P_uEvalRing w r, ← mul_assoc w.P w.X, w.hPX,
        add_mul, one_mul, mul_assoc w.X w.P, P_mul_bEvalRing rs]
      noncomm_ring

theorem Z_mul_bEvalRing :
    ∀ f : BPoly,
      w.Z * bEvalRing W w.X w.Q f =
        bEvalRing W w.X w.Q f * w.Z + bEvalRing W w.X w.Q (bDerivQ f)
  | [] => by simp [bEvalRing, bDerivQ]
  | r :: rs => by
      have hcons : bDerivQ (r :: rs) = uDeriv r :: bDerivQ rs := rfl
      rw [hcons]
      simp only [bEvalRing]
      rw [mul_add, Z_mul_uEvalRing w r, ← mul_assoc w.Z w.X, w.hZX,
        mul_assoc w.X w.Z, Z_mul_bEvalRing rs]
      noncomm_ring

theorem PP_mul_bEvalRing (f : BPoly) :
    (w.P * w.P) * bEvalRing W w.X w.Q f =
      bEvalRing W w.X w.Q f * (w.P * w.P) +
      2 * bEvalRing W w.X w.Q (bDerivX f) * w.P +
      bEvalRing W w.X w.Q (bDerivX (bDerivX f)) := by
  rw [mul_assoc, P_mul_bEvalRing w f, mul_add, ← mul_assoc w.P _ w.P,
    P_mul_bEvalRing w f, P_mul_bEvalRing w (bDerivX f)]
  simp only [two_mul]
  noncomm_ring

theorem PZ_mul_bEvalRing (f : BPoly) :
    (w.P * w.Z) * bEvalRing W w.X w.Q f =
      bEvalRing W w.X w.Q f * (w.P * w.Z) +
      bEvalRing W w.X w.Q (bDerivQ f) * w.P +
      bEvalRing W w.X w.Q (bDerivX f) * w.Z +
      bEvalRing W w.X w.Q (bDerivX (bDerivQ f)) := by
  rw [mul_assoc, Z_mul_bEvalRing w f, mul_add, ← mul_assoc w.P _ w.Z,
    P_mul_bEvalRing w f, P_mul_bEvalRing w (bDerivQ f)]
  noncomm_ring

theorem ZZ_mul_bEvalRing (f : BPoly) :
    (w.Z * w.Z) * bEvalRing W w.X w.Q f =
      bEvalRing W w.X w.Q f * (w.Z * w.Z) +
      2 * bEvalRing W w.X w.Q (bDerivQ f) * w.Z +
      bEvalRing W w.X w.Q (bDerivQ (bDerivQ f)) := by
  rw [mul_assoc, Z_mul_bEvalRing w f, mul_add, ← mul_assoc w.Z _ w.Z,
    Z_mul_bEvalRing w f, Z_mul_bEvalRing w (bDerivQ f)]
  simp only [two_mul]
  noncomm_ring

end Leibniz

/-! ## 2. Quadratic-Momentum Operators, 2-Jets, and the 10-Slot Commutator Formula -/

/-- Cleared-integer quadratic-momentum operator
`a20 P^2 + a11 P Z + a02 Z^2 + a10 P + a01 Z + a00` with `a_{cd} ∈ ℤ[x, q]`. -/
structure QuadOpData where
  a20 : BPoly
  a11 : BPoly
  a02 : BPoly
  a10 : BPoly
  a01 : BPoly
  a00 : BPoly

/-- Evaluation of `A : QuadOpData` in any ring `W` with Weyl quadruple `w`. -/
def evalQuadOp (W : Type*) [Ring W] (w : WeylQuadruple W) (A : QuadOpData) : W :=
  bEvalRing W w.X w.Q A.a20 * (w.P * w.P) +
  bEvalRing W w.X w.Q A.a11 * (w.P * w.Z) +
  bEvalRing W w.X w.Q A.a02 * (w.Z * w.Z) +
  bEvalRing W w.X w.Q A.a10 * w.P +
  bEvalRing W w.X w.Q A.a01 * w.Z +
  bEvalRing W w.X w.Q A.a00

/-- 2-jet of a single slot polynomial `f` (either as `BPoly` polynomials or evaluated `Int`s). -/
structure PolyJet2 where
  v : BPoly
  dx : BPoly
  dq : BPoly
  dxx : BPoly
  dxq : BPoly
  dqq : BPoly

def mkPolyJet2 (f : BPoly) : PolyJet2 :=
  let fx := bDerivX f
  let fq := bDerivQ f
  { v := f
    dx := fx
    dq := fq
    dxx := bDerivX fx
    dxq := bDerivX fq
    dqq := bDerivQ fq }

structure OpPolyJet where
  j20 : PolyJet2
  j11 : PolyJet2
  j02 : PolyJet2
  j10 : PolyJet2
  j01 : PolyJet2
  j00 : PolyJet2

def mkOpPolyJet (A : QuadOpData) : OpPolyJet where
  j20 := mkPolyJet2 A.a20
  j11 := mkPolyJet2 A.a11
  j02 := mkPolyJet2 A.a02
  j10 := mkPolyJet2 A.a10
  j01 := mkPolyJet2 A.a01
  j00 := mkPolyJet2 A.a00

/-- Evaluated integer 2-jet of a single slot at `(vx, vq)`. -/
structure Jet2 where
  v : Int
  dx : Int
  dq : Int
  dxx : Int
  dxq : Int
  dqq : Int

def evalJet2 (f : BPoly) (vx vq : Int) : Jet2 :=
  let j := mkPolyJet2 f
  { v := bEval j.v vx vq
    dx := bEval j.dx vx vq
    dq := bEval j.dq vx vq
    dxx := bEval j.dxx vx vq
    dxq := bEval j.dxq vx vq
    dqq := bEval j.dqq vx vq }

structure OpJet where
  j20 : Jet2
  j11 : Jet2
  j02 : Jet2
  j10 : Jet2
  j01 : Jet2
  j00 : Jet2

def evalOpJet (A : QuadOpData) (vx vq : Int) : OpJet where
  j20 := evalJet2 A.a20 vx vq
  j11 := evalJet2 A.a11 vx vq
  j02 := evalJet2 A.a02 vx vq
  j10 := evalJet2 A.a10 vx vq
  j01 := evalJet2 A.a01 vx vq
  j00 := evalJet2 A.a00 vx vq

/-- Right-multiplying `evalQuadOp W w A` by `bEvalRing W w.X w.Q f` normal-orders `P` and `Z`
to the right in terms of `mkPolyJet2 f`. -/
theorem evalQuadOp_mul_bEvalRing {W : Type*} [Ring W] (w : WeylQuadruple W)
    (A : QuadOpData) (f : BPoly) :
    let jf := mkPolyJet2 f
    evalQuadOp W w A * bEvalRing W w.X w.Q f =
      (bEvalRing W w.X w.Q A.a20 * bEvalRing W w.X w.Q jf.v) * (w.P * w.P) +
      (bEvalRing W w.X w.Q A.a11 * bEvalRing W w.X w.Q jf.v) * (w.P * w.Z) +
      (bEvalRing W w.X w.Q A.a02 * bEvalRing W w.X w.Q jf.v) * (w.Z * w.Z) +
      (2 * (bEvalRing W w.X w.Q A.a20 * bEvalRing W w.X w.Q jf.dx) +
        bEvalRing W w.X w.Q A.a11 * bEvalRing W w.X w.Q jf.dq +
        bEvalRing W w.X w.Q A.a10 * bEvalRing W w.X w.Q jf.v) * w.P +
      (bEvalRing W w.X w.Q A.a11 * bEvalRing W w.X w.Q jf.dx +
        2 * (bEvalRing W w.X w.Q A.a02 * bEvalRing W w.X w.Q jf.dq) +
        bEvalRing W w.X w.Q A.a01 * bEvalRing W w.X w.Q jf.v) * w.Z +
      (bEvalRing W w.X w.Q A.a20 * bEvalRing W w.X w.Q jf.dxx +
        bEvalRing W w.X w.Q A.a11 * bEvalRing W w.X w.Q jf.dxq +
        bEvalRing W w.X w.Q A.a02 * bEvalRing W w.X w.Q jf.dqq +
        bEvalRing W w.X w.Q A.a10 * bEvalRing W w.X w.Q jf.dx +
        bEvalRing W w.X w.Q A.a01 * bEvalRing W w.X w.Q jf.dq +
        bEvalRing W w.X w.Q A.a00 * bEvalRing W w.X w.Q jf.v) := by
  dsimp only [mkPolyJet2, evalQuadOp]
  simp only [add_mul, mul_assoc (bEvalRing W w.X w.Q _),
    PP_mul_bEvalRing w f, PZ_mul_bEvalRing w f, ZZ_mul_bEvalRing w f,
    P_mul_bEvalRing w f, Z_mul_bEvalRing w f, two_mul]
  noncomm_ring

/-- Normalizing `(P^i Z^j) * (P^c Z^d)` using `w.Z * w.P = w.P * w.Z`. -/
private theorem zp_norm {W : Type*} [Ring W] (w : WeylQuadruple W) :
    (w.P * w.Z) * (w.P * w.P) = w.P * w.P * w.P * w.Z ∧
    (w.Z * w.Z) * (w.P * w.P) = w.P * w.P * w.Z * w.Z ∧
    (w.Z * w.Z) * (w.P * w.Z) = w.P * w.Z * w.Z * w.Z ∧
    w.Z * (w.P * w.P) = w.P * w.P * w.Z ∧
    w.Z * (w.P * w.Z) = w.P * w.Z * w.Z ∧
    (w.P * w.Z) * w.P = w.P * w.P * w.Z ∧
    (w.Z * w.Z) * w.P = w.P * w.Z * w.Z ∧
    w.Z * w.P = w.P * w.Z := by
  have hZP : w.Z * w.P = w.P * w.Z := w.hPZ.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hZP⟩
  · calc (w.P * w.Z) * (w.P * w.P) = w.P * (w.Z * w.P) * w.P := by noncomm_ring
      _ = w.P * (w.P * w.Z) * w.P := by rw [hZP]
      _ = w.P * w.P * (w.Z * w.P) := by noncomm_ring
      _ = w.P * w.P * (w.P * w.Z) := by rw [hZP]
      _ = w.P * w.P * w.P * w.Z := by noncomm_ring
  · calc (w.Z * w.Z) * (w.P * w.P) = w.Z * (w.Z * w.P) * w.P := by noncomm_ring
      _ = w.Z * (w.P * w.Z) * w.P := by rw [hZP]
      _ = (w.Z * w.P) * (w.Z * w.P) := by noncomm_ring
      _ = (w.P * w.Z) * (w.P * w.Z) := by rw [hZP]
      _ = w.P * (w.Z * w.P) * w.Z := by noncomm_ring
      _ = w.P * (w.P * w.Z) * w.Z := by rw [hZP]
      _ = w.P * w.P * w.Z * w.Z := by noncomm_ring
  · calc (w.Z * w.Z) * (w.P * w.Z) = w.Z * (w.Z * w.P) * w.Z := by noncomm_ring
      _ = w.Z * (w.P * w.Z) * w.Z := by rw [hZP]
      _ = (w.Z * w.P) * w.Z * w.Z := by noncomm_ring
      _ = w.P * w.Z * w.Z * w.Z := by rw [hZP]
  · calc w.Z * (w.P * w.P) = (w.Z * w.P) * w.P := (mul_assoc _ _ _).symm
      _ = (w.P * w.Z) * w.P := by rw [hZP]
      _ = w.P * (w.Z * w.P) := mul_assoc _ _ _
      _ = w.P * (w.P * w.Z) := by rw [hZP]
      _ = w.P * w.P * w.Z := (mul_assoc _ _ _).symm
  · calc w.Z * (w.P * w.Z) = (w.Z * w.P) * w.Z := (mul_assoc _ _ _).symm
      _ = w.P * w.Z * w.Z := by rw [hZP]
  · calc (w.P * w.Z) * w.P = w.P * (w.Z * w.P) := mul_assoc _ _ _
      _ = w.P * (w.P * w.Z) := by rw [hZP]
      _ = w.P * w.P * w.Z := (mul_assoc _ _ _).symm
  · calc (w.Z * w.Z) * w.P = w.Z * (w.Z * w.P) := mul_assoc _ _ _
      _ = w.Z * (w.P * w.Z) := by rw [hZP]
      _ = (w.Z * w.P) * w.Z := (mul_assoc _ _ _).symm
      _ = w.P * w.Z * w.Z := by rw [hZP]

/-- The 10 non-canceling normal-ordered slots `(3,0), (2,1), (1,2), (0,3), (2,0), (1,1), (0,2),
(1,0), (0,1), (0,0)` of `A * B`, parameterized over any polynomial/integer ring operations. -/
structure PolySlots10 where
  p30 : BPoly
  p21 : BPoly
  p12 : BPoly
  p03 : BPoly
  p20 : BPoly
  p11 : BPoly
  p02 : BPoly
  p10 : BPoly
  p01 : BPoly
  p00 : BPoly

def bSumList : List BPoly → BPoly
  | [] => []
  | [p] => p
  | p :: ps => bAdd p (bSumList ps)

theorem bEvalRing_bSumList (R : Type*) [Ring R] (x q : R) :
    ∀ l : List BPoly, bEvalRing R x q (bSumList l) = (l.map (bEvalRing R x q)).sum
  | [] => by simp [bSumList, bEvalRing]
  | [p] => by simp [bSumList]
  | p :: r :: ps => by
      simp only [bSumList, bEvalRing_bAdd, List.map_cons, List.sum_cons,
        bEvalRing_bSumList R x q (r :: ps)]

theorem bL1_bSumList : ∀ l : List BPoly, bL1 (bSumList l) ≤ (l.map bL1).sum
  | [] => by simp [bSumList, bL1]
  | [p] => by simp [bSumList]
  | p :: r :: ps => by
      simp only [bSumList, List.map_cons, List.sum_cons]
      have h1 := bL1_bAdd p (bSumList (r :: ps))
      have h2 := bL1_bSumList (r :: ps)
      simp only [List.map_cons, List.sum_cons] at h2
      omega

theorem bDegQLe_bSumList {d : Nat} :
    ∀ {l : List BPoly}, (∀ p ∈ l, bDegQLe d p) → bDegQLe d (bSumList l)
  | [], _ => fun _ h => nomatch h
  | [p], h => h p List.mem_cons_self
  | p :: _r :: _ps, h =>
      bDegQLe_bAdd (h p List.mem_cons_self)
        (bDegQLe_bSumList (fun x hx => h x (List.mem_cons_of_mem p hx)))

def prodPoly10 (A B : OpPolyJet) : PolySlots10 where
  p30 := bSumList [bMul A.j20.v B.j10.v, bMul A.j10.v B.j20.v,
    bScale 2 (bMul A.j20.v B.j20.dx), bMul A.j11.v B.j20.dq]
  p21 := bSumList [bMul A.j20.v B.j01.v, bMul A.j11.v B.j10.v, bMul A.j10.v B.j11.v,
    bMul A.j01.v B.j20.v, bScale 2 (bMul A.j20.v B.j11.dx),
    bMul A.j11.v B.j20.dx, bMul A.j11.v B.j11.dq, bScale 2 (bMul A.j02.v B.j20.dq)]
  p12 := bSumList [bMul A.j11.v B.j01.v, bMul A.j02.v B.j10.v, bMul A.j10.v B.j02.v,
    bMul A.j01.v B.j11.v, bScale 2 (bMul A.j20.v B.j02.dx),
    bMul A.j11.v B.j11.dx, bMul A.j11.v B.j02.dq, bScale 2 (bMul A.j02.v B.j11.dq)]
  p03 := bSumList [bMul A.j02.v B.j01.v, bMul A.j01.v B.j02.v,
    bMul A.j11.v B.j02.dx, bScale 2 (bMul A.j02.v B.j02.dq)]
  p20 := bSumList [bMul A.j20.v B.j00.v, bMul A.j10.v B.j10.v, bMul A.j00.v B.j20.v,
    bScale 2 (bMul A.j20.v B.j10.dx), bMul A.j11.v B.j10.dq,
    bMul A.j10.v B.j20.dx, bMul A.j01.v B.j20.dq,
    bMul A.j20.v B.j20.dxx, bMul A.j11.v B.j20.dxq, bMul A.j02.v B.j20.dqq]
  p11 := bSumList [bMul A.j11.v B.j00.v, bMul A.j10.v B.j01.v, bMul A.j01.v B.j10.v,
    bMul A.j00.v B.j11.v, bScale 2 (bMul A.j20.v B.j01.dx),
    bMul A.j11.v B.j10.dx, bMul A.j11.v B.j01.dq, bScale 2 (bMul A.j02.v B.j10.dq),
    bMul A.j10.v B.j11.dx, bMul A.j01.v B.j11.dq,
    bMul A.j20.v B.j11.dxx, bMul A.j11.v B.j11.dxq, bMul A.j02.v B.j11.dqq]
  p02 := bSumList [bMul A.j02.v B.j00.v, bMul A.j01.v B.j01.v, bMul A.j00.v B.j02.v,
    bMul A.j11.v B.j01.dx, bScale 2 (bMul A.j02.v B.j01.dq),
    bMul A.j10.v B.j02.dx, bMul A.j01.v B.j02.dq,
    bMul A.j20.v B.j02.dxx, bMul A.j11.v B.j02.dxq, bMul A.j02.v B.j02.dqq]
  p10 := bSumList [bMul A.j10.v B.j00.v, bMul A.j00.v B.j10.v,
    bScale 2 (bMul A.j20.v B.j00.dx), bMul A.j11.v B.j00.dq,
    bMul A.j10.v B.j10.dx, bMul A.j01.v B.j10.dq,
    bMul A.j20.v B.j10.dxx, bMul A.j11.v B.j10.dxq, bMul A.j02.v B.j10.dqq]
  p01 := bSumList [bMul A.j01.v B.j00.v, bMul A.j00.v B.j01.v,
    bMul A.j11.v B.j00.dx, bScale 2 (bMul A.j02.v B.j00.dq),
    bMul A.j10.v B.j01.dx, bMul A.j01.v B.j01.dq,
    bMul A.j20.v B.j01.dxx, bMul A.j11.v B.j01.dxq, bMul A.j02.v B.j01.dqq]
  p00 := bSumList [bMul A.j00.v B.j00.v,
    bMul A.j10.v B.j00.dx, bMul A.j01.v B.j00.dq,
    bMul A.j20.v B.j00.dxx, bMul A.j11.v B.j00.dxq, bMul A.j02.v B.j00.dqq]

def commPoly10 (A B : QuadOpData) (target : Int) : PolySlots10 :=
  let pAB := prodPoly10 (mkOpPolyJet A) (mkOpPolyJet B)
  let pBA := prodPoly10 (mkOpPolyJet B) (mkOpPolyJet A)
  { p30 := bSub pAB.p30 pBA.p30
    p21 := bSub pAB.p21 pBA.p21
    p12 := bSub pAB.p12 pBA.p12
    p03 := bSub pAB.p03 pBA.p03
    p20 := bSub pAB.p20 pBA.p20
    p11 := bSub pAB.p11 pBA.p11
    p02 := bSub pAB.p02 pBA.p02
    p10 := bSub pAB.p10 pBA.p10
    p01 := bSub pAB.p01 pBA.p01
    p00 := bSub (bSub pAB.p00 pBA.p00) (bConst target) }

/-- Exact 15-slot normal-ordered expansion of `evalQuadOp W w A * evalQuadOp W w B` in `W`. -/
theorem evalQuadOp_mul_eq {W : Type*} [Ring W] (w : WeylQuadruple W) (A B : QuadOpData) :
    let p := prodPoly10 (mkOpPolyJet A) (mkOpPolyJet B)
    let ev := bEvalRing W w.X w.Q
    evalQuadOp W w A * evalQuadOp W w B =
      (ev A.a20 * ev B.a20) * (w.P * w.P * w.P * w.P) +
      (ev A.a20 * ev B.a11 + ev A.a11 * ev B.a20) * (w.P * w.P * w.P * w.Z) +
      (ev A.a20 * ev B.a02 + ev A.a11 * ev B.a11 + ev A.a02 * ev B.a20) *
        (w.P * w.P * w.Z * w.Z) +
      (ev A.a11 * ev B.a02 + ev A.a02 * ev B.a11) * (w.P * w.Z * w.Z * w.Z) +
      (ev A.a02 * ev B.a02) * (w.Z * w.Z * w.Z * w.Z) +
      ev p.p30 * (w.P * w.P * w.P) +
      ev p.p21 * (w.P * w.P * w.Z) +
      ev p.p12 * (w.P * w.Z * w.Z) +
      ev p.p03 * (w.Z * w.Z * w.Z) +
      ev p.p20 * (w.P * w.P) +
      ev p.p11 * (w.P * w.Z) +
      ev p.p02 * (w.Z * w.Z) +
      ev p.p10 * w.P +
      ev p.p01 * w.Z +
      ev p.p00 := by
  dsimp only [prodPoly10, mkOpPolyJet, mkPolyJet2]
  have hB : evalQuadOp W w A * evalQuadOp W w B =
      (evalQuadOp W w A * bEvalRing W w.X w.Q B.a20) * (w.P * w.P) +
      (evalQuadOp W w A * bEvalRing W w.X w.Q B.a11) * (w.P * w.Z) +
      (evalQuadOp W w A * bEvalRing W w.X w.Q B.a02) * (w.Z * w.Z) +
      (evalQuadOp W w A * bEvalRing W w.X w.Q B.a10) * w.P +
      (evalQuadOp W w A * bEvalRing W w.X w.Q B.a01) * w.Z +
      (evalQuadOp W w A * bEvalRing W w.X w.Q B.a00) := by
    unfold evalQuadOp
    noncomm_ring
  rw [hB,
    evalQuadOp_mul_bEvalRing w A B.a20,
    evalQuadOp_mul_bEvalRing w A B.a11,
    evalQuadOp_mul_bEvalRing w A B.a02,
    evalQuadOp_mul_bEvalRing w A B.a10,
    evalQuadOp_mul_bEvalRing w A B.a01,
    evalQuadOp_mul_bEvalRing w A B.a00]
  dsimp only [mkPolyJet2]
  rcases zp_norm w with ⟨hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8⟩
  have rPP : ∀ c20 c11 c02 c10 c01 c00 : W,
      (c20 * (w.P * w.P) + c11 * (w.P * w.Z) + c02 * (w.Z * w.Z) +
        c10 * w.P + c01 * w.Z + c00) * (w.P * w.P) =
      c20 * (w.P * w.P * w.P * w.P) + c11 * (w.P * w.P * w.P * w.Z) +
      c02 * (w.P * w.P * w.Z * w.Z) + c10 * (w.P * w.P * w.P) +
      c01 * (w.P * w.P * w.Z) + c00 * (w.P * w.P) := by
    intro c20 c11 c02 c10 c01 c00
    simp only [add_mul]
    rw [mul_assoc c11 (w.P * w.Z) (w.P * w.P), hz1,
        mul_assoc c02 (w.Z * w.Z) (w.P * w.P), hz2,
        mul_assoc c01 w.Z (w.P * w.P), hz4]
    noncomm_ring
  have rPZ : ∀ c20 c11 c02 c10 c01 c00 : W,
      (c20 * (w.P * w.P) + c11 * (w.P * w.Z) + c02 * (w.Z * w.Z) +
        c10 * w.P + c01 * w.Z + c00) * (w.P * w.Z) =
      c20 * (w.P * w.P * w.P * w.Z) + c11 * (w.P * w.P * w.Z * w.Z) +
      c02 * (w.P * w.Z * w.Z * w.Z) + c10 * (w.P * w.P * w.Z) +
      c01 * (w.P * w.Z * w.Z) + c00 * (w.P * w.Z) := by
    intro c20 c11 c02 c10 c01 c00
    have hm22' : (w.P * w.Z) * (w.P * w.Z) = w.P * w.P * w.Z * w.Z := by
      calc (w.P * w.Z) * (w.P * w.Z) = w.P * ((w.Z * w.P) * w.Z) := by noncomm_ring
        _ = w.P * ((w.P * w.Z) * w.Z) := by rw [hz8]
        _ = w.P * w.P * w.Z * w.Z := by noncomm_ring
    simp only [add_mul]
    rw [mul_assoc c11 (w.P * w.Z) (w.P * w.Z), hm22',
        mul_assoc c02 (w.Z * w.Z) (w.P * w.Z), hz3,
        mul_assoc c01 w.Z (w.P * w.Z), hz5]
    noncomm_ring
  have rZZ : ∀ c20 c11 c02 c10 c01 c00 : W,
      (c20 * (w.P * w.P) + c11 * (w.P * w.Z) + c02 * (w.Z * w.Z) +
        c10 * w.P + c01 * w.Z + c00) * (w.Z * w.Z) =
      c20 * (w.P * w.P * w.Z * w.Z) + c11 * (w.P * w.Z * w.Z * w.Z) +
      c02 * (w.Z * w.Z * w.Z * w.Z) + c10 * (w.P * w.Z * w.Z) +
      c01 * (w.Z * w.Z * w.Z) + c00 * (w.Z * w.Z) := by
    intro c20 c11 c02 c10 c01 c00; noncomm_ring
  have rP : ∀ c20 c11 c02 c10 c01 c00 : W,
      (c20 * (w.P * w.P) + c11 * (w.P * w.Z) + c02 * (w.Z * w.Z) +
        c10 * w.P + c01 * w.Z + c00) * w.P =
      c20 * (w.P * w.P * w.P) + c11 * (w.P * w.P * w.Z) +
      c02 * (w.P * w.Z * w.Z) + c10 * (w.P * w.P) +
      c01 * (w.P * w.Z) + c00 * w.P := by
    intro c20 c11 c02 c10 c01 c00
    simp only [add_mul]
    rw [mul_assoc c11 (w.P * w.Z) w.P, hz6,
        mul_assoc c02 (w.Z * w.Z) w.P, hz7,
        mul_assoc c01 w.Z w.P, hz8]
    noncomm_ring
  have rZ : ∀ c20 c11 c02 c10 c01 c00 : W,
      (c20 * (w.P * w.P) + c11 * (w.P * w.Z) + c02 * (w.Z * w.Z) +
        c10 * w.P + c01 * w.Z + c00) * w.Z =
      c20 * (w.P * w.P * w.Z) + c11 * (w.P * w.Z * w.Z) +
      c02 * (w.Z * w.Z * w.Z) + c10 * (w.P * w.Z) +
      c01 * (w.Z * w.Z) + c00 * w.Z := by
    intro c20 c11 c02 c10 c01 c00; noncomm_ring
  rw [rPP, rPZ, rZZ, rP, rZ]
  simp only [bEvalRing_bSumList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    bEvalRing_bScale, bEvalRing_bMul W w.hXQ, Int.cast_ofNat, add_zero, add_mul, two_mul]
  abel

/-- Exact 10-slot commutator decomposition: all five order-4 momentum terms cancel identically
because `bEvalRing W w.X w.Q A.a_{cd}` and `bEvalRing W w.X w.Q B.a_{c'd'}` commute. -/
theorem evalQuadOp_comm_sub_eq {W : Type*} [Ring W] (w : WeylQuadruple W)
    (A B : QuadOpData) (target : Int) :
    let c := commPoly10 A B target
    let ev := bEvalRing W w.X w.Q
    evalQuadOp W w A * evalQuadOp W w B - evalQuadOp W w B * evalQuadOp W w A - (target : W) =
      ev c.p30 * (w.P * w.P * w.P) +
      ev c.p21 * (w.P * w.P * w.Z) +
      ev c.p12 * (w.P * w.Z * w.Z) +
      ev c.p03 * (w.Z * w.Z * w.Z) +
      ev c.p20 * (w.P * w.P) +
      ev c.p11 * (w.P * w.Z) +
      ev c.p02 * (w.Z * w.Z) +
      ev c.p10 * w.P +
      ev c.p01 * w.Z +
      ev c.p00 := by
  dsimp only [commPoly10]
  rw [evalQuadOp_mul_eq w A B, evalQuadOp_mul_eq w B A]
  have hc20_20 := commute_bEvalRing W w.hXQ B.a20 A.a20
  have hc20_11 := commute_bEvalRing W w.hXQ B.a11 A.a20
  have hc11_20 := commute_bEvalRing W w.hXQ B.a20 A.a11
  have hc20_02 := commute_bEvalRing W w.hXQ B.a02 A.a20
  have hc11_11 := commute_bEvalRing W w.hXQ B.a11 A.a11
  have hc02_20 := commute_bEvalRing W w.hXQ B.a20 A.a02
  have hc11_02 := commute_bEvalRing W w.hXQ B.a02 A.a11
  have hc02_11 := commute_bEvalRing W w.hXQ B.a11 A.a02
  have hc02_02 := commute_bEvalRing W w.hXQ B.a02 A.a02
  simp only [bEvalRing_bSub, bEvalRing_bConst, sub_mul, add_mul]
  rw [hc20_20, hc20_11, hc11_20, hc20_02, hc11_11, hc02_20, hc11_02, hc02_11, hc02_02]
  abel

/-! ## 3. Fast Integer 10-Slot Kronecker Evaluator & Degree / `L1` Certificate Bridge -/

structure Slots10 where
  p30 : Int
  p21 : Int
  p12 : Int
  p03 : Int
  p20 : Int
  p11 : Int
  p02 : Int
  p10 : Int
  p01 : Int
  p00 : Int

def prod10 (A B : OpJet) : Slots10 where
  p30 := A.j20.v * B.j10.v + A.j10.v * B.j20.v + 2 * (A.j20.v * B.j20.dx) + A.j11.v * B.j20.dq
  p21 := A.j20.v * B.j01.v + A.j11.v * B.j10.v + A.j10.v * B.j11.v + A.j01.v * B.j20.v +
         2 * (A.j20.v * B.j11.dx) + A.j11.v * B.j20.dx + A.j11.v * B.j11.dq +
         2 * (A.j02.v * B.j20.dq)
  p12 := A.j11.v * B.j01.v + A.j02.v * B.j10.v + A.j10.v * B.j02.v + A.j01.v * B.j11.v +
         2 * (A.j20.v * B.j02.dx) + A.j11.v * B.j11.dx + A.j11.v * B.j02.dq +
         2 * (A.j02.v * B.j11.dq)
  p03 := A.j02.v * B.j01.v + A.j01.v * B.j02.v + A.j11.v * B.j02.dx + 2 * (A.j02.v * B.j02.dq)
  p20 := A.j20.v * B.j00.v + A.j10.v * B.j10.v + A.j00.v * B.j20.v +
         2 * (A.j20.v * B.j10.dx) + A.j11.v * B.j10.dq + A.j10.v * B.j20.dx + A.j01.v * B.j20.dq +
         A.j20.v * B.j20.dxx + A.j11.v * B.j20.dxq + A.j02.v * B.j20.dqq
  p11 := A.j11.v * B.j00.v + A.j10.v * B.j01.v + A.j01.v * B.j10.v + A.j00.v * B.j11.v +
         2 * (A.j20.v * B.j01.dx) + A.j11.v * B.j10.dx + A.j11.v * B.j01.dq +
         2 * (A.j02.v * B.j10.dq) + A.j10.v * B.j11.dx + A.j01.v * B.j11.dq +
         A.j20.v * B.j11.dxx + A.j11.v * B.j11.dxq + A.j02.v * B.j11.dqq
  p02 := A.j02.v * B.j00.v + A.j01.v * B.j01.v + A.j00.v * B.j02.v +
         A.j11.v * B.j01.dx + 2 * (A.j02.v * B.j01.dq) + A.j10.v * B.j02.dx + A.j01.v * B.j02.dq +
         A.j20.v * B.j02.dxx + A.j11.v * B.j02.dxq + A.j02.v * B.j02.dqq
  p10 := A.j10.v * B.j00.v + A.j00.v * B.j10.v +
         2 * (A.j20.v * B.j00.dx) + A.j11.v * B.j00.dq + A.j10.v * B.j10.dx + A.j01.v * B.j10.dq +
         A.j20.v * B.j10.dxx + A.j11.v * B.j10.dxq + A.j02.v * B.j10.dqq
  p01 := A.j01.v * B.j00.v + A.j00.v * B.j01.v +
         A.j11.v * B.j00.dx + 2 * (A.j02.v * B.j00.dq) + A.j10.v * B.j01.dx + A.j01.v * B.j01.dq +
         A.j20.v * B.j01.dxx + A.j11.v * B.j01.dxq + A.j02.v * B.j01.dqq
  p00 := A.j00.v * B.j00.v + A.j10.v * B.j00.dx + A.j01.v * B.j00.dq +
         A.j20.v * B.j00.dxx + A.j11.v * B.j00.dxq + A.j02.v * B.j00.dqq

def checkCommJet (A B : OpJet) (target : Int) : Bool :=
  let ab := prod10 A B
  let ba := prod10 B A
  (ab.p30 - ba.p30 == 0) && (ab.p21 - ba.p21 == 0) && (ab.p12 - ba.p12 == 0) &&
  (ab.p03 - ba.p03 == 0) && (ab.p20 - ba.p20 == 0) && (ab.p11 - ba.p11 == 0) &&
  (ab.p02 - ba.p02 == 0) && (ab.p10 - ba.p10 == 0) && (ab.p01 - ba.p01 == 0) &&
  (ab.p00 - ba.p00 - target == 0)

theorem bEval_prodPoly10 (A B : QuadOpData) (vx vq : Int) :
    let P := prodPoly10 (mkOpPolyJet A) (mkOpPolyJet B)
    let J := prod10 (evalOpJet A vx vq) (evalOpJet B vx vq)
    bEval P.p30 vx vq = J.p30 ∧ bEval P.p21 vx vq = J.p21 ∧
    bEval P.p12 vx vq = J.p12 ∧ bEval P.p03 vx vq = J.p03 ∧
    bEval P.p20 vx vq = J.p20 ∧ bEval P.p11 vx vq = J.p11 ∧
    bEval P.p02 vx vq = J.p02 ∧ bEval P.p10 vx vq = J.p10 ∧
    bEval P.p01 vx vq = J.p01 ∧ bEval P.p00 vx vq = J.p00 := by
  dsimp only [prodPoly10, prod10, evalOpJet, evalJet2, mkOpPolyJet]
  simp only [← bEvalRing_int vx vq, bEvalRing_bSumList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, bEvalRing_bScale, bEvalRing_bMul Int (Int.mul_comm vx vq)]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Global Kronecker parameters: `M = 2^1000`, `Bq = 2^1001`, `Dq = 46`, `Bx = Bq^47`. -/
def kronBoundJet : Int := intPowNat (intPowNat 2 48) 10   -- 2^480
def kronBoundTarget : Int := intPowNat (intPowNat 2 48) 20 -- 2^960
def kronM : Int := intPowNat (intPowNat 2 50) 20          -- 2^1000
def kronDq : Nat := 46
def kronBq : Int := 2 * kronM
def kronBx : Int := intPowNat kronBq (kronDq + 1)

theorem kronM_pos : 1 ≤ kronM :=
  intPowNat_pos (intPowNat_pos (by decide) 50) 20

theorem kron_jet_mul_bound {x y : Int} (hx : x ≤ kronBoundJet) (hy : y ≤ kronBoundJet)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    x * y ≤ kronBoundTarget := by
  have hsq : kronBoundJet * kronBoundJet = kronBoundTarget := rfl
  rw [← hsq]
  exact Int.mul_le_mul hx hy hy0 (Int.le_trans hx0 hx)

theorem kron_twenty_six_targets_lt_M : 27 * kronBoundTarget < kronM := by decide

/-- Boolean check that all 6 components of a 2-jet have `q`-degree `≤ 22` and `‖·‖₁ ≤ 2^480`. -/
def checkPolyJet2Bounded (j : PolyJet2) : Bool :=
  bDegQLeBool 22 j.v && decide (bL1 j.v ≤ kronBoundJet) &&
  bDegQLeBool 22 j.dx && decide (bL1 j.dx ≤ kronBoundJet) &&
  bDegQLeBool 22 j.dq && decide (bL1 j.dq ≤ kronBoundJet) &&
  bDegQLeBool 22 j.dxx && decide (bL1 j.dxx ≤ kronBoundJet) &&
  bDegQLeBool 22 j.dxq && decide (bL1 j.dxq ≤ kronBoundJet) &&
  bDegQLeBool 22 j.dqq && decide (bL1 j.dqq ≤ kronBoundJet)

def checkQuadOpBounded (A : QuadOpData) : Bool :=
  let j := mkOpPolyJet A
  checkPolyJet2Bounded j.j20 && checkPolyJet2Bounded j.j11 &&
  checkPolyJet2Bounded j.j02 && checkPolyJet2Bounded j.j10 &&
  checkPolyJet2Bounded j.j01 && checkPolyJet2Bounded j.j00

structure PolyJet2Bounded (j : PolyJet2) : Prop where
  dv : bDegQLe 22 j.v
  lv : bL1 j.v ≤ kronBoundJet
  ddx : bDegQLe 22 j.dx
  ldx : bL1 j.dx ≤ kronBoundJet
  ddq : bDegQLe 22 j.dq
  ldq : bL1 j.dq ≤ kronBoundJet
  ddxx : bDegQLe 22 j.dxx
  ldxx : bL1 j.dxx ≤ kronBoundJet
  ddxq : bDegQLe 22 j.dxq
  ldxq : bL1 j.dxq ≤ kronBoundJet
  ddqq : bDegQLe 22 j.dqq
  ldqq : bL1 j.dqq ≤ kronBoundJet

theorem polyJet2Bounded_of_bool {j : PolyJet2} (h : checkPolyJet2Bounded j = true) :
    PolyJet2Bounded j := by
  unfold checkPolyJet2Bounded at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  exact ⟨bDegQLe_of_bool h1, h2, bDegQLe_of_bool h3, h4, bDegQLe_of_bool h5, h6,
    bDegQLe_of_bool h7, h8, bDegQLe_of_bool h9, h10, bDegQLe_of_bool h11, h12⟩

private theorem term_deg_l1 {P Q : BPoly}
    (dP : bDegQLe 22 P) (lP : bL1 P ≤ kronBoundJet)
    (dQ : bDegQLe 22 Q) (lQ : bL1 Q ≤ kronBoundJet) :
    bDegQLe kronDq (bMul P Q) ∧ bL1 (bMul P Q) ≤ kronBoundTarget := by
  refine ⟨bDegQLe_mono (by decide : 22 + 22 + 1 ≤ kronDq) (bDegQLe_bMul dP dQ), ?_⟩
  exact Int.le_trans (bL1_bMul P Q) (kron_jet_mul_bound lP lQ (bL1_nonneg P) (bL1_nonneg Q))

private theorem term2_deg_l1 {P Q : BPoly}
    (dP : bDegQLe 22 P) (lP : bL1 P ≤ kronBoundJet)
    (dQ : bDegQLe 22 Q) (lQ : bL1 Q ≤ kronBoundJet) :
    bDegQLe kronDq (bScale 2 (bMul P Q)) ∧ bL1 (bScale 2 (bMul P Q)) ≤ 2 * kronBoundTarget := by
  rcases term_deg_l1 dP lP dQ lQ with ⟨hd, hl⟩
  refine ⟨bDegQLe_bScale 2 hd, ?_⟩
  rw [bL1_bScale]
  change (2 : Int) * bL1 (bMul P Q) ≤ 2 * kronBoundTarget
  omega

private theorem prodPoly10_bounds {A B : OpPolyJet}
    (h20A : PolyJet2Bounded A.j20) (h11A : PolyJet2Bounded A.j11)
    (h02A : PolyJet2Bounded A.j02) (h10A : PolyJet2Bounded A.j10)
    (h01A : PolyJet2Bounded A.j01) (h00A : PolyJet2Bounded A.j00)
    (h20B : PolyJet2Bounded B.j20) (h11B : PolyJet2Bounded B.j11)
    (h02B : PolyJet2Bounded B.j02) (h10B : PolyJet2Bounded B.j10)
    (h01B : PolyJet2Bounded B.j01) (h00B : PolyJet2Bounded B.j00) :
    let P := prodPoly10 A B
    (bDegQLe kronDq P.p30 ∧ bL1 P.p30 ≤ 13 * kronBoundTarget) ∧
    (bDegQLe kronDq P.p21 ∧ bL1 P.p21 ≤ 13 * kronBoundTarget) ∧
    (bDegQLe kronDq P.p12 ∧ bL1 P.p12 ≤ 13 * kronBoundTarget) ∧
    (bDegQLe kronDq P.p03 ∧ bL1 P.p03 ≤ 13 * kronBoundTarget) ∧
    (bDegQLe kronDq P.p20 ∧ bL1 P.p20 ≤ 13 * kronBoundTarget) ∧
    (bDegQLe kronDq P.p11 ∧ bL1 P.p11 ≤ 15 * kronBoundTarget) ∧
    (bDegQLe kronDq P.p02 ∧ bL1 P.p02 ≤ 13 * kronBoundTarget) ∧
    (bDegQLe kronDq P.p10 ∧ bL1 P.p10 ≤ 13 * kronBoundTarget) ∧
    (bDegQLe kronDq P.p01 ∧ bL1 P.p01 ≤ 13 * kronBoundTarget) ∧
    (bDegQLe kronDq P.p00 ∧ bL1 P.p00 ≤ 13 * kronBoundTarget) := by
  have hT0 : 0 ≤ kronBoundTarget := intPowNat_nonneg (intPowNat_nonneg (by decide) 48) 20
  -- Helper macro-like lemma for lists of bounded terms!
  have sum_bd : ∀ {l : List BPoly} {k : Int},
      l ≠ [] → (∀ p ∈ l, bDegQLe kronDq p) → (l.map bL1).sum ≤ k →
      bDegQLe kronDq (bSumList l) ∧ bL1 (bSumList l) ≤ k := by
    intro l k _ hd hl
    exact ⟨bDegQLe_bSumList hd, Int.le_trans (bL1_bSumList l) hl⟩
  dsimp only [prodPoly10]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases term_deg_l1 h20A.dv h20A.lv h10B.dv h10B.lv with ⟨d1, l1⟩
    rcases term_deg_l1 h10A.dv h10A.lv h20B.dv h20B.lv with ⟨d2, l2⟩
    rcases term2_deg_l1 h20A.dv h20A.lv h20B.ddx h20B.ldx with ⟨d3, l3⟩
    rcases term_deg_l1 h11A.dv h11A.lv h20B.ddq h20B.ldq with ⟨d4, l4⟩
    apply sum_bd (by simp)
    · intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · rcases term_deg_l1 h20A.dv h20A.lv h01B.dv h01B.lv with ⟨d1, l1⟩
    rcases term_deg_l1 h11A.dv h11A.lv h10B.dv h10B.lv with ⟨d2, l2⟩
    rcases term_deg_l1 h10A.dv h10A.lv h11B.dv h11B.lv with ⟨d3, l3⟩
    rcases term_deg_l1 h01A.dv h01A.lv h20B.dv h20B.lv with ⟨d4, l4⟩
    rcases term2_deg_l1 h20A.dv h20A.lv h11B.ddx h11B.ldx with ⟨d5, l5⟩
    rcases term_deg_l1 h11A.dv h11A.lv h20B.ddx h20B.ldx with ⟨d6, l6⟩
    rcases term_deg_l1 h11A.dv h11A.lv h11B.ddq h11B.ldq with ⟨d7, l7⟩
    rcases term2_deg_l1 h02A.dv h02A.lv h20B.ddq h20B.ldq with ⟨d8, l8⟩
    apply sum_bd (by simp)
    · intro p hp; simp at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · rcases term_deg_l1 h11A.dv h11A.lv h01B.dv h01B.lv with ⟨d1, l1⟩
    rcases term_deg_l1 h02A.dv h02A.lv h10B.dv h10B.lv with ⟨d2, l2⟩
    rcases term_deg_l1 h10A.dv h10A.lv h02B.dv h02B.lv with ⟨d3, l3⟩
    rcases term_deg_l1 h01A.dv h01A.lv h11B.dv h11B.lv with ⟨d4, l4⟩
    rcases term2_deg_l1 h20A.dv h20A.lv h02B.ddx h02B.ldx with ⟨d5, l5⟩
    rcases term_deg_l1 h11A.dv h11A.lv h11B.ddx h11B.ldx with ⟨d6, l6⟩
    rcases term_deg_l1 h11A.dv h11A.lv h02B.ddq h02B.ldq with ⟨d7, l7⟩
    rcases term2_deg_l1 h02A.dv h02A.lv h11B.ddq h11B.ldq with ⟨d8, l8⟩
    apply sum_bd (by simp)
    · intro p hp; simp at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · rcases term_deg_l1 h02A.dv h02A.lv h01B.dv h01B.lv with ⟨d1, l1⟩
    rcases term_deg_l1 h01A.dv h01A.lv h02B.dv h02B.lv with ⟨d2, l2⟩
    rcases term_deg_l1 h11A.dv h11A.lv h02B.ddx h02B.ldx with ⟨d3, l3⟩
    rcases term2_deg_l1 h02A.dv h02A.lv h02B.ddq h02B.ldq with ⟨d4, l4⟩
    apply sum_bd (by simp)
    · intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · rcases term_deg_l1 h20A.dv h20A.lv h00B.dv h00B.lv with ⟨d1, l1⟩
    rcases term_deg_l1 h10A.dv h10A.lv h10B.dv h10B.lv with ⟨d2, l2⟩
    rcases term_deg_l1 h00A.dv h00A.lv h20B.dv h20B.lv with ⟨d3, l3⟩
    rcases term2_deg_l1 h20A.dv h20A.lv h10B.ddx h10B.ldx with ⟨d4, l4⟩
    rcases term_deg_l1 h11A.dv h11A.lv h10B.ddq h10B.ldq with ⟨d5, l5⟩
    rcases term_deg_l1 h10A.dv h10A.lv h20B.ddx h20B.ldx with ⟨d6, l6⟩
    rcases term_deg_l1 h01A.dv h01A.lv h20B.ddq h20B.ldq with ⟨d7, l7⟩
    rcases term_deg_l1 h20A.dv h20A.lv h20B.ddxx h20B.ldxx with ⟨d8, l8⟩
    rcases term_deg_l1 h11A.dv h11A.lv h20B.ddxq h20B.ldxq with ⟨d9, l9⟩
    rcases term_deg_l1 h02A.dv h02A.lv h20B.ddqq h20B.ldqq with ⟨d10, l10⟩
    apply sum_bd (by simp)
    · intro p hp; simp at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · rcases term_deg_l1 h11A.dv h11A.lv h00B.dv h00B.lv with ⟨d1, l1⟩
    rcases term_deg_l1 h10A.dv h10A.lv h01B.dv h01B.lv with ⟨d2, l2⟩
    rcases term_deg_l1 h01A.dv h01A.lv h10B.dv h10B.lv with ⟨d3, l3⟩
    rcases term_deg_l1 h00A.dv h00A.lv h11B.dv h11B.lv with ⟨d4, l4⟩
    rcases term2_deg_l1 h20A.dv h20A.lv h01B.ddx h01B.ldx with ⟨d5, l5⟩
    rcases term_deg_l1 h11A.dv h11A.lv h10B.ddx h10B.ldx with ⟨d6, l6⟩
    rcases term_deg_l1 h11A.dv h11A.lv h01B.ddq h01B.ldq with ⟨d7, l7⟩
    rcases term2_deg_l1 h02A.dv h02A.lv h10B.ddq h10B.ldq with ⟨d8, l8⟩
    rcases term_deg_l1 h10A.dv h10A.lv h11B.ddx h11B.ldx with ⟨d9, l9⟩
    rcases term_deg_l1 h01A.dv h01A.lv h11B.ddq h11B.ldq with ⟨d10, l10⟩
    rcases term_deg_l1 h20A.dv h20A.lv h11B.ddxx h11B.ldxx with ⟨d11, l11⟩
    rcases term_deg_l1 h11A.dv h11A.lv h11B.ddxq h11B.ldxq with ⟨d12, l12⟩
    rcases term_deg_l1 h02A.dv h02A.lv h11B.ddqq h11B.ldqq with ⟨d13, l13⟩
    apply sum_bd (by simp)
    · intro p hp; simp at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        assumption
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · rcases term_deg_l1 h02A.dv h02A.lv h00B.dv h00B.lv with ⟨d1, l1⟩
    rcases term_deg_l1 h01A.dv h01A.lv h01B.dv h01B.lv with ⟨d2, l2⟩
    rcases term_deg_l1 h00A.dv h00A.lv h02B.dv h02B.lv with ⟨d3, l3⟩
    rcases term_deg_l1 h11A.dv h11A.lv h01B.ddx h01B.ldx with ⟨d4, l4⟩
    rcases term2_deg_l1 h02A.dv h02A.lv h01B.ddq h01B.ldq with ⟨d5, l5⟩
    rcases term_deg_l1 h10A.dv h10A.lv h02B.ddx h02B.ldx with ⟨d6, l6⟩
    rcases term_deg_l1 h01A.dv h01A.lv h02B.ddq h02B.ldq with ⟨d7, l7⟩
    rcases term_deg_l1 h20A.dv h20A.lv h02B.ddxx h02B.ldxx with ⟨d8, l8⟩
    rcases term_deg_l1 h11A.dv h11A.lv h02B.ddxq h02B.ldxq with ⟨d9, l9⟩
    rcases term_deg_l1 h02A.dv h02A.lv h02B.ddqq h02B.ldqq with ⟨d10, l10⟩
    apply sum_bd (by simp)
    · intro p hp; simp at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · rcases term_deg_l1 h10A.dv h10A.lv h00B.dv h00B.lv with ⟨d1, l1⟩
    rcases term_deg_l1 h00A.dv h00A.lv h10B.dv h10B.lv with ⟨d2, l2⟩
    rcases term2_deg_l1 h20A.dv h20A.lv h00B.ddx h00B.ldx with ⟨d3, l3⟩
    rcases term_deg_l1 h11A.dv h11A.lv h00B.ddq h00B.ldq with ⟨d4, l4⟩
    rcases term_deg_l1 h10A.dv h10A.lv h10B.ddx h10B.ldx with ⟨d5, l5⟩
    rcases term_deg_l1 h01A.dv h01A.lv h10B.ddq h10B.ldq with ⟨d6, l6⟩
    rcases term_deg_l1 h20A.dv h20A.lv h10B.ddxx h10B.ldxx with ⟨d7, l7⟩
    rcases term_deg_l1 h11A.dv h11A.lv h10B.ddxq h10B.ldxq with ⟨d8, l8⟩
    rcases term_deg_l1 h02A.dv h02A.lv h10B.ddqq h10B.ldqq with ⟨d9, l9⟩
    apply sum_bd (by simp)
    · intro p hp; simp at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · rcases term_deg_l1 h01A.dv h01A.lv h00B.dv h00B.lv with ⟨d1, l1⟩
    rcases term_deg_l1 h00A.dv h00A.lv h01B.dv h01B.lv with ⟨d2, l2⟩
    rcases term_deg_l1 h11A.dv h11A.lv h00B.ddx h00B.ldx with ⟨d3, l3⟩
    rcases term2_deg_l1 h02A.dv h02A.lv h00B.ddq h00B.ldq with ⟨d4, l4⟩
    rcases term_deg_l1 h10A.dv h10A.lv h01B.ddx h01B.ldx with ⟨d5, l5⟩
    rcases term_deg_l1 h01A.dv h01A.lv h01B.ddq h01B.ldq with ⟨d6, l6⟩
    rcases term_deg_l1 h20A.dv h20A.lv h01B.ddxx h01B.ldxx with ⟨d7, l7⟩
    rcases term_deg_l1 h11A.dv h11A.lv h01B.ddxq h01B.ldxq with ⟨d8, l8⟩
    rcases term_deg_l1 h02A.dv h02A.lv h01B.ddqq h01B.ldqq with ⟨d9, l9⟩
    apply sum_bd (by simp)
    · intro p hp; simp at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · rcases term_deg_l1 h00A.dv h00A.lv h00B.dv h00B.lv with ⟨d1, l1⟩
    rcases term_deg_l1 h10A.dv h10A.lv h00B.ddx h00B.ldx with ⟨d2, l2⟩
    rcases term_deg_l1 h01A.dv h01A.lv h00B.ddq h00B.ldq with ⟨d3, l3⟩
    rcases term_deg_l1 h20A.dv h20A.lv h00B.ddxx h00B.ldxx with ⟨d4, l4⟩
    rcases term_deg_l1 h11A.dv h11A.lv h00B.ddxq h00B.ldxq with ⟨d5, l5⟩
    rcases term_deg_l1 h02A.dv h02A.lv h00B.ddqq h00B.ldqq with ⟨d6, l6⟩
    apply sum_bd (by simp)
    · intro p hp; simp at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

/-- **Main 10-Slot Kronecker Commutator Certificate Theorem:**
If `checkQuadOpBounded A`, `checkQuadOpBounded B`, `(target.natAbs : Int) ≤ kronBoundTarget`, and
`checkCommJet (evalOpJet A kronBx kronBq) (evalOpJet B kronBx kronBq) target = true`, then
`evalQuadOp W w A * evalQuadOp W w B - evalQuadOp W w B * evalQuadOp W w A = (target : W)` in `W`. -/
theorem evalQuadOp_comm_eq_of_kron {W : Type*} [Ring W] (w : WeylQuadruple W)
    (A B : QuadOpData) (target : Int)
    (hA : checkQuadOpBounded A = true)
    (hB : checkQuadOpBounded B = true)
    (ht : (target.natAbs : Int) ≤ kronBoundTarget)
    (hkron : checkCommJet (evalOpJet A kronBx kronBq) (evalOpJet B kronBx kronBq) target = true) :
    evalQuadOp W w A * evalQuadOp W w B - evalQuadOp W w B * evalQuadOp W w A = (target : W) := by
  unfold checkQuadOpBounded at hA hB
  simp only [Bool.and_eq_true] at hA hB
  rcases hA with ⟨⟨⟨⟨⟨ha20, ha11⟩, ha02⟩, ha10⟩, ha01⟩, ha00⟩
  rcases hB with ⟨⟨⟨⟨⟨hb20, hb11⟩, hb02⟩, hb10⟩, hb01⟩, hb00⟩
  have bAB := prodPoly10_bounds
    (polyJet2Bounded_of_bool ha20) (polyJet2Bounded_of_bool ha11)
    (polyJet2Bounded_of_bool ha02) (polyJet2Bounded_of_bool ha10)
    (polyJet2Bounded_of_bool ha01) (polyJet2Bounded_of_bool ha00)
    (polyJet2Bounded_of_bool hb20) (polyJet2Bounded_of_bool hb11)
    (polyJet2Bounded_of_bool hb02) (polyJet2Bounded_of_bool hb10)
    (polyJet2Bounded_of_bool hb01) (polyJet2Bounded_of_bool hb00)
  have bBA := prodPoly10_bounds
    (polyJet2Bounded_of_bool hb20) (polyJet2Bounded_of_bool hb11)
    (polyJet2Bounded_of_bool hb02) (polyJet2Bounded_of_bool hb10)
    (polyJet2Bounded_of_bool hb01) (polyJet2Bounded_of_bool hb00)
    (polyJet2Bounded_of_bool ha20) (polyJet2Bounded_of_bool ha11)
    (polyJet2Bounded_of_bool ha02) (polyJet2Bounded_of_bool ha10)
    (polyJet2Bounded_of_bool ha01) (polyJet2Bounded_of_bool ha00)
  rcases bAB with ⟨ab30, ab21, ab12, ab03, ab20, ab11, ab02, ab10, ab01, ab00⟩
  rcases bBA with ⟨ba30, ba21, ba12, ba03, ba20, ba11, ba02, ba10, ba01, ba00⟩
  unfold checkCommJet at hkron
  simp only [Bool.and_eq_true, beq_iff_eq] at hkron
  rcases hkron with ⟨⟨⟨⟨⟨⟨⟨⟨⟨e30, e21⟩, e12⟩, e03⟩, e20⟩, e11⟩, e02⟩, e10⟩, e01⟩, e00⟩
  have hEvAB := bEval_prodPoly10 A B kronBx kronBq
  have hEvBA := bEval_prodPoly10 B A kronBx kronBq
  have hMlt := kron_twenty_six_targets_lt_M
  have hTpos : 0 ≤ kronBoundTarget := intPowNat_nonneg (intPowNat_nonneg (by decide) 48) 20
  have sub_zero : ∀ {P Q : BPoly} {k : Int},
      k ≤ 15 →
      bDegQLe kronDq P → bL1 P ≤ k * kronBoundTarget →
      bDegQLe kronDq Q → bL1 Q ≤ k * kronBoundTarget →
      bEval P kronBx kronBq - bEval Q kronBx kronBq = 0 →
      bEvalRing W w.X w.Q (bSub P Q) = 0 := by
    intro P Q k hk dP lP dQ lQ hev
    apply bEvalRing_eq_zero_of_kron W w.X w.Q kronM_pos (bDegQLe_bSub dP dQ)
    · have hs := bL1_bSub P Q
      have hk1 : k * kronBoundTarget ≤ 15 * kronBoundTarget :=
        Int.mul_le_mul_of_nonneg_right hk hTpos
      -- Wait: 30 * kronBoundTarget < kronM since 30 < 2^40! Let's prove 31 * kronBoundTarget < kronM!
      have h31 : 31 * kronBoundTarget < kronM := by decide
      omega
    · change bEval (bSub P Q) kronBx kronBq = 0
      rw [← bEvalRing_int, bEvalRing_bSub, bEvalRing_int, bEvalRing_int]
      exact hev
  have z30 : bEvalRing W w.X w.Q (commPoly10 A B target).p30 = 0 :=
    sub_zero (by decide) ab30.1 ab30.2 ba30.1 ba30.2 (by rw [hEvAB.1, hEvBA.1]; exact e30)
  have z21 : bEvalRing W w.X w.Q (commPoly10 A B target).p21 = 0 :=
    sub_zero (by decide) ab21.1 ab21.2 ba21.1 ba21.2 (by rw [hEvAB.2.1, hEvBA.2.1]; exact e21)
  have z12 : bEvalRing W w.X w.Q (commPoly10 A B target).p12 = 0 :=
    sub_zero (by decide) ab12.1 ab12.2 ba12.1 ba12.2 (by rw [hEvAB.2.2.1, hEvBA.2.2.1]; exact e12)
  have z03 : bEvalRing W w.X w.Q (commPoly10 A B target).p03 = 0 :=
    sub_zero (by decide) ab03.1 ab03.2 ba03.1 ba03.2 (by rw [hEvAB.2.2.2.1, hEvBA.2.2.2.1]; exact e03)
  have z20 : bEvalRing W w.X w.Q (commPoly10 A B target).p20 = 0 :=
    sub_zero (by decide) ab20.1 ab20.2 ba20.1 ba20.2 (by rw [hEvAB.2.2.2.2.1, hEvBA.2.2.2.2.1]; exact e20)
  have z11 : bEvalRing W w.X w.Q (commPoly10 A B target).p11 = 0 :=
    sub_zero (by decide) ab11.1 ab11.2 ba11.1 ba11.2 (by rw [hEvAB.2.2.2.2.2.1, hEvBA.2.2.2.2.2.1]; exact e11)
  have z02 : bEvalRing W w.X w.Q (commPoly10 A B target).p02 = 0 :=
    sub_zero (by decide) ab02.1 ab02.2 ba02.1 ba02.2 (by rw [hEvAB.2.2.2.2.2.2.1, hEvBA.2.2.2.2.2.2.1]; exact e02)
  have z10 : bEvalRing W w.X w.Q (commPoly10 A B target).p10 = 0 :=
    sub_zero (by decide) ab10.1 ab10.2 ba10.1 ba10.2 (by rw [hEvAB.2.2.2.2.2.2.2.1, hEvBA.2.2.2.2.2.2.2.1]; exact e10)
  have z01 : bEvalRing W w.X w.Q (commPoly10 A B target).p01 = 0 :=
    sub_zero (by decide) ab01.1 ab01.2 ba01.1 ba01.2 (by rw [hEvAB.2.2.2.2.2.2.2.2.1, hEvBA.2.2.2.2.2.2.2.2.1]; exact e01)
  have z00 : bEvalRing W w.X w.Q (commPoly10 A B target).p00 = 0 := by
    dsimp only [commPoly10]
    apply bEvalRing_eq_zero_of_kron W w.X w.Q kronM_pos
    · apply bDegQLe_bSub (bDegQLe_bSub ab00.1 ba00.1)
      intro r hr; simp [bConst] at hr; subst hr; simp
    · have hs1 := bL1_bSub (bSub (prodPoly10 (mkOpPolyJet A) (mkOpPolyJet B)).p00
          (prodPoly10 (mkOpPolyJet B) (mkOpPolyJet A)).p00) (bConst target)
      have hs2 := bL1_bSub (prodPoly10 (mkOpPolyJet A) (mkOpPolyJet B)).p00
          (prodPoly10 (mkOpPolyJet B) (mkOpPolyJet A)).p00
      have hct : bL1 (bConst target) = (target.natAbs : Int) := by simp [bConst, bL1, uL1]
      have h31 : 31 * kronBoundTarget < kronM := by decide
      have hab00 : bL1 (prodPoly10 (mkOpPolyJet A) (mkOpPolyJet B)).p00 ≤ 13 * kronBoundTarget :=
        ab00.2
      have hba00 : bL1 (prodPoly10 (mkOpPolyJet B) (mkOpPolyJet A)).p00 ≤ 13 * kronBoundTarget :=
        ba00.2
      omega
    · change bEval (bSub (bSub (prodPoly10 (mkOpPolyJet A) (mkOpPolyJet B)).p00
          (prodPoly10 (mkOpPolyJet B) (mkOpPolyJet A)).p00) (bConst target)) kronBx kronBq = 0
      rw [← bEvalRing_int, bEvalRing_bSub, bEvalRing_bSub, bEvalRing_bConst,
        bEvalRing_int, bEvalRing_int, hEvAB.2.2.2.2.2.2.2.2.2, hEvBA.2.2.2.2.2.2.2.2.2]
      exact e00
  have hsub := evalQuadOp_comm_sub_eq w A B target
  dsimp only at hsub
  rw [z30, z21, z12, z03, z20, z11, z02, z10, z01, z00] at hsub
  simp only [zero_mul, add_zero] at hsub
  exact sub_eq_zero.mp hsub

end Dixmier2D
