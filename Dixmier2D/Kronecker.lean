/-
Copyright 2026 Tyler Wildberger.
Clean-room Lean 4.36.0 formalization of exact univariate/bivariate integer polynomial arithmetic,
Horner and projective-shift evaluators, submultiplicative L1 bounds, and Bivariate Kronecker
Unicity for pure-kernel (zero `native_decide`) Weyl-algebra identity verification.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Dixmier2D

/-! ## 1. Structurally Recursive Integer Powers & Polynomial Types -/

/-- Little-endian univariate integer polynomial `∑_{i ≥ 0} c_i T^i`. -/
abbrev UPoly := List Int

/-- Little-endian bivariate integer polynomial `∑_{a ≥ 0} x^a (∑_{b ≥ 0} c_{a,b} q^b)`. -/
abbrev BPoly := List UPoly

/-- Structurally recursive integer power (reduces in Lean's kernel via `rfl` with zero
`WellFounded.fix` overhead). -/
def intPowNat (base : Int) : Nat → Int
  | 0 => 1
  | n + 1 => base * intPowNat base n

@[simp]
theorem intPowNat_zero (base : Int) : intPowNat base 0 = 1 := rfl

@[simp]
theorem intPowNat_succ (base : Int) (n : Nat) :
    intPowNat base (n + 1) = base * intPowNat base n := rfl

theorem intPowNat_pos {base : Int} (hb : 1 ≤ base) : ∀ n : Nat, 1 ≤ intPowNat base n
  | 0 => by simp
  | n + 1 => by
      rw [intPowNat_succ]
      have h1 := intPowNat_pos hb n
      calc (1 : Int) = 1 * 1 := rfl
        _ ≤ base * intPowNat base n := Int.mul_le_mul hb h1 (by omega) (by omega)

theorem intPowNat_nonneg {base : Int} (hb : 0 ≤ base) : ∀ n : Nat, 0 ≤ intPowNat base n
  | 0 => by simp
  | n + 1 => by
      rw [intPowNat_succ]
      exact Int.mul_nonneg hb (intPowNat_nonneg hb n)

/-! ## 2. Integer Horner Evaluators & Ring Evaluation -/

/-- Horner evaluation of `p : UPoly` at `v : Int`. -/
def uEval : UPoly → Int → Int
  | [], _ => 0
  | c :: cs, v => c + v * uEval cs v

/-- Nested Horner evaluation of `P : BPoly` at `(vx, vq) : Int × Int`. -/
def bEval : BPoly → Int → Int → Int
  | [], _, _ => 0
  | r :: rs, vx, vq => uEval r vq + vx * bEval rs vx vq

/-- Horner evaluation of `p : UPoly` at `t : R` in an arbitrary ring `R`. -/
def uEvalRing (R : Type*) [Ring R] (t : R) : UPoly → R
  | [] => 0
  | c :: cs => (c : R) + t * uEvalRing R t cs

/-- Nested Horner evaluation of `P : BPoly` at `(x, q)` in an arbitrary ring `R`. -/
def bEvalRing (R : Type*) [Ring R] (x q : R) : BPoly → R
  | [] => 0
  | r :: rs => uEvalRing R q r + x * bEvalRing R x q rs

theorem uEvalRing_int (v : Int) : ∀ p : UPoly, uEvalRing Int v p = uEval p v
  | [] => rfl
  | c :: cs => by simp [uEvalRing, uEval, uEvalRing_int v cs]

theorem bEvalRing_int (vx vq : Int) : ∀ P : BPoly, bEvalRing Int vx vq P = bEval P vx vq
  | [] => rfl
  | r :: rs => by simp [bEvalRing, bEval, uEvalRing_int, bEvalRing_int vx vq rs]

theorem uEvalRing_eq_zero_of_all_zero (R : Type*) [Ring R] (t : R) :
    ∀ {p : UPoly}, (∀ c ∈ p, c = 0) → uEvalRing R t p = 0
  | [], _ => rfl
  | c :: cs, h => by
      have hc : c = 0 := h c List.mem_cons_self
      have hcs : uEvalRing R t cs = 0 :=
        uEvalRing_eq_zero_of_all_zero R t (fun d hd => h d (List.mem_cons_of_mem c hd))
      simp [uEvalRing, hc, hcs]

theorem bEvalRing_eq_zero_of_all_zero (R : Type*) [Ring R] (x q : R) :
    ∀ {P : BPoly}, (∀ r ∈ P, ∀ c ∈ r, c = 0) → bEvalRing R x q P = 0
  | [], _ => rfl
  | r :: rs, h => by
      have hr : uEvalRing R q r = 0 :=
        uEvalRing_eq_zero_of_all_zero R q (h r List.mem_cons_self)
      have hrs : bEvalRing R x q rs = 0 :=
        bEvalRing_eq_zero_of_all_zero R x q (fun r' hr' => h r' (List.mem_cons_of_mem r hr'))
      simp [bEvalRing, hr, hrs]

/-! ## 3. Polynomial Arithmetic & Ring Homomorphism Laws -/

def uAdd : UPoly → UPoly → UPoly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: uAdd as bs

def uNeg (p : UPoly) : UPoly := p.map (- ·)

def uSub (p q : UPoly) : UPoly := uAdd p (uNeg q)

def uScale (s : Int) (p : UPoly) : UPoly := p.map (s * ·)

def uMul : UPoly → UPoly → UPoly
  | [], _ => []
  | a :: as, q => uAdd (uScale a q) (0 :: uMul as q)

def bAdd : BPoly → BPoly → BPoly
  | [], Q => Q
  | P, [] => P
  | r :: rs, s :: ss => uAdd r s :: bAdd rs ss

def bNeg (P : BPoly) : BPoly := P.map uNeg

def bSub (P Q : BPoly) : BPoly := bAdd P (bNeg Q)

def bScale (s : Int) (P : BPoly) : BPoly := P.map (uScale s)

def bMul : BPoly → BPoly → BPoly
  | [], _ => []
  | r :: rs, Q => bAdd (Q.map (uMul r)) ([] :: bMul rs Q)

def bShiftX : Nat → BPoly → BPoly
  | 0, P => P
  | k + 1, P => [] :: bShiftX k P

def bConst (c : Int) : BPoly := [[c]]

theorem bEvalRing_bConst (R : Type*) [Ring R] (x q : R) (c : Int) :
    bEvalRing R x q (bConst c) = (c : R) := by
  simp [bConst, bEvalRing, uEvalRing]

theorem uEvalRing_uAdd (R : Type*) [Ring R] (t : R) :
    ∀ p q : UPoly, uEvalRing R t (uAdd p q) = uEvalRing R t p + uEvalRing R t q
  | [], q => by simp [uAdd, uEvalRing]
  | a :: as, [] => by simp [uAdd, uEvalRing]
  | a :: as, b :: bs => by
      simp only [uAdd, uEvalRing, Int.cast_add, uEvalRing_uAdd R t as bs, mul_add]
      abel

theorem uEvalRing_uNeg (R : Type*) [Ring R] (t : R) :
    ∀ p : UPoly, uEvalRing R t (uNeg p) = - uEvalRing R t p
  | [] => by simp [uNeg, uEvalRing]
  | a :: as => by
      have hcons : uNeg (a :: as) = (-a) :: uNeg as := rfl
      rw [hcons, uEvalRing, uEvalRing, Int.cast_neg, uEvalRing_uNeg R t as, mul_neg]
      abel

theorem uEvalRing_uSub (R : Type*) [Ring R] (t : R) (p q : UPoly) :
    uEvalRing R t (uSub p q) = uEvalRing R t p - uEvalRing R t q := by
  rw [uSub, uEvalRing_uAdd, uEvalRing_uNeg, sub_eq_add_neg]

theorem uEvalRing_uScale (R : Type*) [Ring R] (t : R) (s : Int) :
    ∀ p : UPoly, uEvalRing R t (uScale s p) = (s : R) * uEvalRing R t p
  | [] => by simp [uScale, uEvalRing]
  | a :: as => by
      have hcons : uScale s (a :: as) = (s * a) :: uScale s as := rfl
      rw [hcons, uEvalRing, uEvalRing, Int.cast_mul, uEvalRing_uScale R t s as,
        mul_add, ← mul_assoc, ← mul_assoc]
      congr 2
      exact (Int.cast_commute s t).eq.symm

theorem commute_t_uEvalRing (R : Type*) [Ring R] (t : R) :
    ∀ q : UPoly, t * uEvalRing R t q = uEvalRing R t q * t
  | [] => by simp [uEvalRing]
  | b :: bs => by
      simp only [uEvalRing, mul_add, add_mul]
      congr 1
      · exact (Int.cast_commute b t).eq.symm
      · rw [mul_assoc, commute_t_uEvalRing R t bs]

theorem uEvalRing_uMul (R : Type*) [Ring R] (t : R) :
    ∀ p q : UPoly, uEvalRing R t (uMul p q) = uEvalRing R t p * uEvalRing R t q
  | [], _ => by simp [uMul, uEvalRing]
  | a :: as, q => by
      simp only [uMul, uEvalRing_uAdd, uEvalRing_uScale, uEvalRing, Int.cast_zero, zero_add,
        uEvalRing_uMul R t as q, add_mul, mul_assoc]

theorem bEvalRing_bAdd (R : Type*) [Ring R] (x q : R) :
    ∀ P Q : BPoly, bEvalRing R x q (bAdd P Q) = bEvalRing R x q P + bEvalRing R x q Q
  | [], Q => by simp [bAdd, bEvalRing]
  | r :: rs, [] => by simp [bAdd, bEvalRing]
  | r :: rs, s :: ss => by
      simp only [bAdd, bEvalRing, uEvalRing_uAdd, bEvalRing_bAdd R x q rs ss, mul_add]
      abel

theorem bEvalRing_bNeg (R : Type*) [Ring R] (x q : R) :
    ∀ P : BPoly, bEvalRing R x q (bNeg P) = - bEvalRing R x q P
  | [] => by simp [bNeg, bEvalRing]
  | r :: rs => by
      have hcons : bNeg (r :: rs) = uNeg r :: bNeg rs := rfl
      rw [hcons, bEvalRing, bEvalRing, uEvalRing_uNeg, bEvalRing_bNeg R x q rs, mul_neg]
      abel

theorem bEvalRing_bSub (R : Type*) [Ring R] (x q : R) (P Q : BPoly) :
    bEvalRing R x q (bSub P Q) = bEvalRing R x q P - bEvalRing R x q Q := by
  rw [bSub, bEvalRing_bAdd, bEvalRing_bNeg, sub_eq_add_neg]

theorem bEvalRing_bScale (R : Type*) [Ring R] (x q : R) (s : Int) :
    ∀ P : BPoly, bEvalRing R x q (bScale s P) = (s : R) * bEvalRing R x q P
  | [] => by simp [bScale, bEvalRing]
  | r :: rs => by
      have hcons : bScale s (r :: rs) = uScale s r :: bScale s rs := rfl
      rw [hcons, bEvalRing, bEvalRing, uEvalRing_uScale, bEvalRing_bScale R x q s rs,
        mul_add, ← mul_assoc, ← mul_assoc]
      congr 2
      exact (Int.cast_commute s x).eq.symm

theorem commute_x_uEvalRing_of_comm (R : Type*) [Ring R] {x q : R} (hxq : x * q = q * x) :
    ∀ r : UPoly, x * uEvalRing R q r = uEvalRing R q r * x
  | [] => by simp [uEvalRing]
  | c :: cs => by
      simp only [uEvalRing, mul_add, add_mul]
      congr 1
      · exact (Int.cast_commute c x).eq.symm
      · rw [← mul_assoc, hxq, mul_assoc, commute_x_uEvalRing_of_comm R hxq cs, mul_assoc]

theorem commute_uEvalRing_same (R : Type*) [Ring R] (q : R) :
    ∀ r s : UPoly, uEvalRing R q r * uEvalRing R q s = uEvalRing R q s * uEvalRing R q r
  | [], _ => by simp [uEvalRing]
  | c :: cs, s => by
      simp only [uEvalRing, add_mul, mul_add]
      congr 1
      · exact (Int.cast_commute c (uEvalRing R q s)).eq
      · rw [mul_assoc, commute_uEvalRing_same R q cs s, ← mul_assoc,
          commute_t_uEvalRing R q s, mul_assoc]

theorem commute_uEvalRing_bEvalRing_of_comm (R : Type*) [Ring R] {x q : R} (hxq : x * q = q * x)
    (r : UPoly) : ∀ Q : BPoly,
      uEvalRing R q r * bEvalRing R x q Q = bEvalRing R x q Q * uEvalRing R q r
  | [] => by simp [bEvalRing]
  | s :: ss => by
      simp only [bEvalRing, mul_add, add_mul]
      congr 1
      · exact commute_uEvalRing_same R q r s
      · rw [← mul_assoc, ← commute_x_uEvalRing_of_comm R hxq r, mul_assoc,
          commute_uEvalRing_bEvalRing_of_comm R hxq r ss, mul_assoc]

theorem commute_x_bEvalRing_of_comm (R : Type*) [Ring R] {x q : R} (hxq : x * q = q * x) :
    ∀ S : BPoly, x * bEvalRing R x q S = bEvalRing R x q S * x
  | [] => by simp [bEvalRing]
  | s :: ss => by
      simp only [bEvalRing, mul_add, add_mul]
      congr 1
      · exact commute_x_uEvalRing_of_comm R hxq s
      · rw [mul_assoc, commute_x_bEvalRing_of_comm R hxq ss]

theorem commute_bEvalRing (R : Type*) [Ring R] {x q : R} (hxq : x * q = q * x) :
    ∀ P Q : BPoly, bEvalRing R x q P * bEvalRing R x q Q = bEvalRing R x q Q * bEvalRing R x q P
  | [], _ => by simp [bEvalRing]
  | r :: rs, Q => by
      simp only [bEvalRing, add_mul, mul_add]
      congr 1
      · exact commute_uEvalRing_bEvalRing_of_comm R hxq r Q
      · rw [mul_assoc, commute_bEvalRing R hxq rs Q, ← mul_assoc,
          commute_x_bEvalRing_of_comm R hxq Q, mul_assoc]

theorem bEvalRing_map_uMul (R : Type*) [Ring R] {x q : R} (hxq : x * q = q * x) (r : UPoly) :
    ∀ Q : BPoly, bEvalRing R x q (Q.map (uMul r)) = uEvalRing R q r * bEvalRing R x q Q
  | [] => by simp [bEvalRing]
  | s :: ss => by
      simp only [List.map_cons, bEvalRing, uEvalRing_uMul, bEvalRing_map_uMul R hxq r ss, mul_add]
      congr 1
      rw [← mul_assoc, commute_x_uEvalRing_of_comm R hxq r, mul_assoc]

theorem bEvalRing_bMul (R : Type*) [Ring R] {x q : R} (hxq : x * q = q * x) :
    ∀ P Q : BPoly, bEvalRing R x q (bMul P Q) = bEvalRing R x q P * bEvalRing R x q Q
  | [], _ => by simp [bMul, bEvalRing]
  | r :: rs, Q => by
      simp only [bMul, bEvalRing_bAdd, bEvalRing_map_uMul R hxq, bEvalRing, uEvalRing, zero_add,
        bEvalRing_bMul R hxq rs Q, add_mul, mul_assoc]

theorem bEvalRing_bShiftX (R : Type*) [Ring R] (x q : R) :
    ∀ (k : Nat) (P : BPoly), bEvalRing R x q (bShiftX k P) = x ^ k * bEvalRing R x q P
  | 0, P => by simp [bShiftX]
  | k + 1, P => by
      simp only [bShiftX, bEvalRing, uEvalRing, zero_add, bEvalRing_bShiftX R x q k P,
        pow_succ', mul_assoc]

/-! ## 4. Formal Partial Derivatives `∂_x`, `∂_q` and Projective Shift `T_N` -/

def uDeriv : UPoly → UPoly
  | [] => []
  | _ :: cs => uAdd cs (0 :: uDeriv cs)

def bDerivX : BPoly → BPoly
  | [] => []
  | _ :: rs => bAdd rs ([] :: bDerivX rs)

def bDerivQ (P : BPoly) : BPoly := P.map uDeriv

/-- The polynomial `2 + x q` in `ℤ[x, q]`, equal to `x (q + 2 x⁻¹)` upon localization. -/
def polyXQ2 : BPoly := [[2], [0, 1]]

theorem bEvalRing_polyXQ2 (R : Type*) [Ring R] (x q : R) :
    bEvalRing R x q polyXQ2 = 2 + x * q := by
  simp [polyXQ2, bEvalRing, uEvalRing]

/-- Homogeneous lift of a univariate `q`-polynomial `row` (`row.length ≤ m + 1`) to
`x^m row((2 + x q) / x) ∈ ℤ[x, q]`. -/
def uHomogPoly : Nat → UPoly → BPoly
  | _, [] => []
  | 0, c :: _ => [[c]]
  | m + 1, c :: cs => bAdd (bShiftX (m + 1) [[c]]) (bMul polyXQ2 (uHomogPoly m cs))

/-- Projective shift `(T_N P)(x, q) = x^N P(-x, q + 2/x)` for `deg_q(P) ≤ N`. -/
def bProjT (N : Nat) : BPoly → BPoly
  | [] => []
  | r :: rs => bSub (uHomogPoly N r) (bShiftX 1 (bProjT N rs))

/-- Direct integer evaluator for `uHomogPoly m row` at `(vx, vq)` (reference specification). -/
def uHomogEval : Nat → UPoly → Int → Int → Int
  | _, [], _, _ => 0
  | 0, c :: _, _, _ => c
  | m + 1, c :: cs, vx, vq =>
      intPowNat vx (m + 1) * c + (2 + vx * vq) * uHomogEval m cs vx vq

/-- Precomputes `[vx^m, vx^(m-1), ..., vx^1]` in `m` multiplications total so `bProjTEval`
does not recompute big-integer powers `vx^k` on every row and column. -/
def mkRevPows (vx : Int) : Nat → List Int
  | 0 => []
  | m + 1 =>
      match mkRevPows vx m with
      | [] => [vx]
      | p :: ps => (vx * p) :: p :: ps

theorem mkRevPows_eq (vx : Int) :
    ∀ m : Nat, mkRevPows vx (m + 1) = intPowNat vx (m + 1) :: mkRevPows vx m
  | 0 => by simp [mkRevPows, intPowNat]
  | m + 1 => by
      have ih := mkRevPows_eq vx m
      conv_lhs => unfold mkRevPows
      rw [ih]
      simp [intPowNat]

def uHomogEvalPows : List Int → Int → UPoly → Int
  | _, _, [] => 0
  | [], _, c :: _ => c
  | p :: ps, u, c :: cs =>
      (if c == 0 then 0 else p * c) + u * uHomogEvalPows ps u cs

theorem uHomogEvalPows_eq (vx vq : Int) :
    ∀ (m : Nat) (row : UPoly),
      uHomogEvalPows (mkRevPows vx m) (2 + vx * vq) row = uHomogEval m row vx vq
  | 0, [] => rfl
  | m + 1, [] => by rw [mkRevPows_eq]; rfl
  | 0, c :: _ => rfl
  | m + 1, c :: cs => by
      rw [mkRevPows_eq, uHomogEvalPows, uHomogEvalPows_eq vx vq m cs, uHomogEval]
      by_cases hc : c = 0
      · subst hc; simp
      · simp [hc]

def bProjTEvalLoop (pows : List Int) (u vx : Int) : BPoly → Int
  | [] => 0
  | r :: rs => uHomogEvalPows pows u r - vx * bProjTEvalLoop pows u vx rs

/-- Direct integer evaluator for `bProjT N P` at `(vx, vq)` using precomputed `mkRevPows vx N`. -/
def bProjTEval (N : Nat) (P : BPoly) (vx vq : Int) : Int :=
  bProjTEvalLoop (mkRevPows vx N) (2 + vx * vq) vx P

theorem intPow_eq_intPowNat (vx : Int) : ∀ n : Nat, vx ^ n = intPowNat vx n
  | 0 => by simp
  | n + 1 => by simp [pow_succ', intPowNat_succ, intPow_eq_intPowNat vx n]

theorem bEval_uHomogPoly (vx vq : Int) :
    ∀ (m : Nat) (row : UPoly), bEval (uHomogPoly m row) vx vq = uHomogEval m row vx vq
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, c :: _ => by simp [uHomogPoly, uHomogEval, bEval, uEval]
  | m + 1, c :: cs => by
      rw [← bEvalRing_int, uHomogPoly, bEvalRing_bAdd, bEvalRing_bShiftX,
        bEvalRing_bMul Int (Int.mul_comm vx vq), bEvalRing_polyXQ2,
        bEvalRing_int vx vq [[c]], bEvalRing_int vx vq (uHomogPoly m cs),
        bEval_uHomogPoly vx vq m cs, uHomogEval, intPow_eq_intPowNat]
      simp [bEval, uEval]

theorem bEval_bProjTEvalLoop (N : Nat) (vx vq : Int) :
    ∀ P : BPoly,
      bEval (bProjT N P) vx vq = bProjTEvalLoop (mkRevPows vx N) (2 + vx * vq) vx P
  | [] => rfl
  | r :: rs => by
      rw [← bEvalRing_int, bProjT, bEvalRing_bSub, bEvalRing_bShiftX, pow_one,
        bEvalRing_int vx vq (uHomogPoly N r), bEvalRing_int vx vq (bProjT N rs),
        bEval_uHomogPoly, ← uHomogEvalPows_eq, bEval_bProjTEvalLoop N vx vq rs, bProjTEvalLoop]

theorem bEval_bProjT (N : Nat) (vx vq : Int) (P : BPoly) :
    bEval (bProjT N P) vx vq = bProjTEval N P vx vq :=
  bEval_bProjTEvalLoop N vx vq P

theorem bEvalRing_uHomogPoly (L : Type*) [Ring L] {x xInv q : L}
    (hxq : x * q = q * x) (hxx : x * xInv = 1) (hxx' : xInv * x = 1) :
    ∀ {m : Nat} {row : UPoly}, row.length ≤ m + 1 →
      bEvalRing L x q (uHomogPoly m row) = x ^ m * uEvalRing L (q + 2 * xInv) row
  | 0, [], _ => by simp [uHomogPoly, bEvalRing, uEvalRing]
  | _ + 1, [], _ => by simp [uHomogPoly, bEvalRing, uEvalRing]
  | 0, [c], _ => by simp [uHomogPoly, bEvalRing, uEvalRing]
  | 0, _ :: _ :: _, hlen => by simp at hlen
  | m + 1, c :: cs, hlen => by
      have hcs : cs.length ≤ m + 1 := by simp at hlen; omega
      rw [uHomogPoly, bEvalRing_bAdd, bEvalRing_bShiftX, bEvalRing_bMul L hxq,
        bEvalRing_polyXQ2, bEvalRing_uHomogPoly L hxq hxx hxx' hcs]
      have hc : bEvalRing L x q [[c]] = (c : L) := by simp [bEvalRing, uEvalRing]
      rw [hc]
      have h2x : (2 : L) * x = x * 2 := by
        simpa using (Int.cast_commute (2 : Int) x).eq
      have hx_comm_pow : ∀ k : Nat, (q + 2 * xInv) * x ^ k = x ^ k * (q + 2 * xInv) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ', ← mul_assoc]
            have h1 : (q + 2 * xInv) * x = x * (q + 2 * xInv) := by
              simp only [add_mul, mul_add, hxq]
              congr 1
              calc (2 : L) * xInv * x = (2 : L) * (xInv * x) := mul_assoc _ _ _
                _ = 2 := by rw [hxx', mul_one]
                _ = (2 : L) * (x * xInv) := by rw [hxx, mul_one]
                _ = (2 * x) * xInv := (mul_assoc _ _ _).symm
                _ = (x * 2) * xInv := by rw [h2x]
                _ = x * (2 * xInv) := mul_assoc _ _ _
            rw [h1, mul_assoc, ih, ← mul_assoc]
      have hfactor : (2 + x * q) * (x ^ m * uEvalRing L (q + 2 * xInv) cs) =
          x ^ (m + 1) * ((q + 2 * xInv) * uEvalRing L (q + 2 * xInv) cs) := by
        have h2xq : (2 : L) + x * q = x * (q + 2 * xInv) := by
          rw [mul_add]
          have h2 : x * (2 * xInv) = 2 := by
            calc x * (2 * xInv) = (x * 2) * xInv := (mul_assoc _ _ _).symm
              _ = (2 * x) * xInv := by rw [← h2x]
              _ = 2 * (x * xInv) := mul_assoc _ _ _
              _ = 2 := by rw [hxx, mul_one]
          rw [h2, add_comm]
        rw [h2xq, mul_assoc, ← mul_assoc (q + 2 * xInv), hx_comm_pow m,
          mul_assoc (x ^ m), ← mul_assoc x (x ^ m), ← pow_succ']
      rw [hfactor, uEvalRing, mul_add]

theorem bEvalRing_bProjT (L : Type*) [Ring L] {x xInv q : L}
    (hxq : x * q = q * x) (hxx : x * xInv = 1) (hxx' : xInv * x = 1) {N : Nat} :
    ∀ {P : BPoly}, (∀ r ∈ P, r.length ≤ N + 1) →
      bEvalRing L x q (bProjT N P) = x ^ N * bEvalRing L (-x) (q + 2 * xInv) P
  | [], _ => by simp [bProjT, bEvalRing]
  | r :: rs, hP => by
      rw [bProjT, bEvalRing_bSub, bEvalRing_bShiftX, pow_one,
        bEvalRing_uHomogPoly L hxq hxx hxx' (hP r List.mem_cons_self),
        bEvalRing_bProjT L hxq hxx hxx' (fun s hs => hP s (List.mem_cons_of_mem r hs)),
        bEvalRing, mul_add]
      have hpow_neg : x * (x ^ N * bEvalRing L (-x) (q + 2 * xInv) rs) =
          -(x ^ N * ((-x) * bEvalRing L (-x) (q + 2 * xInv) rs)) := by
        have hxc : x * x ^ N = x ^ N * x := by
          clear * -
          induction N with
          | zero => simp
          | succ k ih => rw [pow_succ, ← mul_assoc, ih]
        rw [← mul_assoc, hxc, mul_assoc, neg_mul, mul_neg]
        abel
      rw [hpow_neg, sub_neg_eq_add]

/-! ## 5. Submultiplicative `L1` Norm, `q`-Degree Bounds, and Bivariate Kronecker Unicity -/

def uL1 : UPoly → Int
  | [] => 0
  | c :: cs => (c.natAbs : Int) + uL1 cs

def bL1 : BPoly → Int
  | [] => 0
  | r :: rs => uL1 r + bL1 rs

def bDegQLe (d : Nat) (P : BPoly) : Prop := ∀ r ∈ P, r.length ≤ d + 1

def bDegQLeBool (d : Nat) (P : BPoly) : Bool :=
  P.all (fun r => decide (r.length ≤ d + 1))

theorem bDegQLe_of_bool {d : Nat} {P : BPoly} (h : bDegQLeBool d P = true) : bDegQLe d P := by
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

theorem uL1_nonneg : ∀ p : UPoly, 0 ≤ uL1 p
  | [] => Int.le_refl 0
  | _ :: cs => Int.add_nonneg (Int.natCast_nonneg _) (uL1_nonneg cs)

theorem bL1_nonneg : ∀ P : BPoly, 0 ≤ bL1 P
  | [] => Int.le_refl 0
  | r :: rs => Int.add_nonneg (uL1_nonneg r) (bL1_nonneg rs)

theorem int_natAbs_add_le (a b : Int) :
    ((a + b).natAbs : Int) ≤ (a.natAbs : Int) + (b.natAbs : Int) := by
  exact_mod_cast Int.natAbs_add_le a b

theorem int_natAbs_mul (a b : Int) :
    ((a * b).natAbs : Int) = (a.natAbs : Int) * (b.natAbs : Int) := by
  rw [Int.natAbs_mul, Nat.cast_mul]

theorem uL1_uAdd : ∀ p q : UPoly, uL1 (uAdd p q) ≤ uL1 p + uL1 q
  | [], q => by simp [uAdd, uL1]
  | a :: as, [] => by simp [uAdd, uL1]
  | a :: as, b :: bs => by
      simp only [uAdd, uL1]
      have h1 := int_natAbs_add_le a b
      have h2 := uL1_uAdd as bs
      omega

theorem uL1_uNeg : ∀ p : UPoly, uL1 (uNeg p) = uL1 p
  | [] => rfl
  | a :: as => by
      have hcons : uNeg (a :: as) = (-a) :: uNeg as := rfl
      rw [hcons, uL1, uL1, Int.natAbs_neg, uL1_uNeg as]

theorem uL1_uScale (s : Int) : ∀ p : UPoly, uL1 (uScale s p) = (s.natAbs : Int) * uL1 p
  | [] => by simp [uScale, uL1]
  | a :: as => by
      have hcons : uScale s (a :: as) = (s * a) :: uScale s as := rfl
      rw [hcons, uL1, uL1, int_natAbs_mul, uL1_uScale s as, Int.mul_add]

theorem uL1_uMul : ∀ p q : UPoly, uL1 (uMul p q) ≤ uL1 p * uL1 q
  | [], _ => by simp [uMul, uL1]
  | a :: as, q => by
      simp only [uMul, uL1]
      have hadd := uL1_uAdd (uScale a q) (0 :: uMul as q)
      rw [uL1_uScale] at hadd
      simp only [uL1, Int.natAbs_zero, Nat.cast_zero, zero_add] at hadd
      have hmul := uL1_uMul as q
      rw [Int.add_mul]
      omega

theorem bL1_bAdd : ∀ P Q : BPoly, bL1 (bAdd P Q) ≤ bL1 P + bL1 Q
  | [], Q => by simp [bAdd, bL1]
  | r :: rs, [] => by simp [bAdd, bL1]
  | r :: rs, s :: ss => by
      simp only [bAdd, bL1]
      have h1 := uL1_uAdd r s
      have h2 := bL1_bAdd rs ss
      omega

theorem bL1_bNeg : ∀ P : BPoly, bL1 (bNeg P) = bL1 P
  | [] => rfl
  | r :: rs => by
      have hcons : bNeg (r :: rs) = uNeg r :: bNeg rs := rfl
      rw [hcons, bL1, bL1, uL1_uNeg, bL1_bNeg rs]

theorem bL1_bSub (P Q : BPoly) : bL1 (bSub P Q) ≤ bL1 P + bL1 Q := by
  rw [bSub, ← bL1_bNeg Q]
  exact bL1_bAdd P (bNeg Q)

theorem bL1_bScale (s : Int) : ∀ P : BPoly, bL1 (bScale s P) = (s.natAbs : Int) * bL1 P
  | [] => by simp [bScale, bL1]
  | r :: rs => by
      have hcons : bScale s (r :: rs) = uScale s r :: bScale s rs := rfl
      rw [hcons, bL1, bL1, uL1_uScale, bL1_bScale s rs, Int.mul_add]

theorem bL1_map_uMul (r : UPoly) : ∀ Q : BPoly, bL1 (Q.map (uMul r)) ≤ uL1 r * bL1 Q
  | [] => by simp [bL1]
  | s :: ss => by
      simp only [List.map_cons, bL1, Int.mul_add]
      have h1 := uL1_uMul r s
      have h2 := bL1_map_uMul r ss
      omega

theorem bL1_bMul : ∀ P Q : BPoly, bL1 (bMul P Q) ≤ bL1 P * bL1 Q
  | [], _ => by simp [bMul, bL1]
  | r :: rs, Q => by
      simp only [bMul, bL1]
      have hadd := bL1_bAdd (Q.map (uMul r)) ([] :: bMul rs Q)
      simp only [bL1, uL1, zero_add] at hadd
      have h1 := bL1_map_uMul r Q
      have h2 := bL1_bMul rs Q
      rw [Int.add_mul]
      omega

theorem bL1_bShiftX : ∀ (k : Nat) (P : BPoly), bL1 (bShiftX k P) = bL1 P
  | 0, _ => rfl
  | k + 1, P => by simp [bShiftX, bL1, uL1, bL1_bShiftX k P]

theorem bL1_uHomogPoly : ∀ (m : Nat) (row : UPoly),
    bL1 (uHomogPoly m row) ≤ intPowNat 3 m * uL1 row
  | 0, [] => by simp [uHomogPoly, bL1, uL1]
  | _ + 1, [] => by simp [uHomogPoly, bL1, uL1]
  | 0, c :: cs => by
      simp only [uHomogPoly, bL1, uL1, intPowNat_zero, one_mul, add_zero]
      have := uL1_nonneg cs
      omega
  | m + 1, c :: cs => by
      simp only [uHomogPoly]
      have hadd := bL1_bAdd (bShiftX (m + 1) [[c]]) (bMul polyXQ2 (uHomogPoly m cs))
      rw [bL1_bShiftX] at hadd
      have hmul := bL1_bMul polyXQ2 (uHomogPoly m cs)
      have hxq2 : bL1 polyXQ2 = 3 := rfl
      rw [hxq2] at hmul
      have hih := bL1_uHomogPoly m cs
      have hc : bL1 [[c]] = (c.natAbs : Int) := by rfl
      rw [hc] at hadd
      have h3pos : 1 ≤ intPowNat 3 (m + 1) := intPowNat_pos (by decide) (m + 1)
      have hc_le : (c.natAbs : Int) ≤ intPowNat 3 (m + 1) * (c.natAbs : Int) := by
        calc (c.natAbs : Int) = 1 * (c.natAbs : Int) := (one_mul _).symm
          _ ≤ intPowNat 3 (m + 1) * (c.natAbs : Int) :=
              Int.mul_le_mul_of_nonneg_right h3pos (Int.natCast_nonneg _)
      have h3ih : 3 * (intPowNat 3 m * uL1 cs) = intPowNat 3 (m + 1) * uL1 cs := by
        rw [intPowNat_succ]; ring
      have hfinal : intPowNat 3 (m + 1) * uL1 (c :: cs) =
          intPowNat 3 (m + 1) * (c.natAbs : Int) + intPowNat 3 (m + 1) * uL1 cs := by
        simp only [uL1, Int.mul_add]
      omega

theorem bL1_bProjT (N : Nat) : ∀ P : BPoly, bL1 (bProjT N P) ≤ intPowNat 3 N * bL1 P
  | [] => by simp [bProjT, bL1]
  | r :: rs => by
      simp only [bProjT, bL1, Int.mul_add]
      have hsub := bL1_bSub (uHomogPoly N r) (bShiftX 1 (bProjT N rs))
      rw [bL1_bShiftX] at hsub
      have h1 := bL1_uHomogPoly N r
      have h2 := bL1_bProjT N rs
      omega

theorem length_uAdd : ∀ p q : UPoly, (uAdd p q).length ≤ max p.length q.length
  | [], q => by simp [uAdd]
  | a :: as, [] => by simp [uAdd]
  | a :: as, b :: bs => by
      simp only [uAdd, List.length_cons]
      have := length_uAdd as bs
      omega

theorem length_uNeg (p : UPoly) : (uNeg p).length = p.length := by simp [uNeg]

theorem length_uScale (s : Int) (p : UPoly) : (uScale s p).length = p.length := by simp [uScale]

theorem length_uMul : ∀ p q : UPoly, (uMul p q).length ≤ p.length + q.length
  | [], _ => by simp [uMul]
  | a :: as, q => by
      simp only [uMul, List.length_cons]
      have h1 := length_uAdd (uScale a q) (0 :: uMul as q)
      rw [length_uScale, List.length_cons] at h1
      have h2 := length_uMul as q
      omega

theorem bDegQLe_mono {d₁ d₂ : Nat} (hd : d₁ ≤ d₂) {P : BPoly} (hP : bDegQLe d₁ P) :
    bDegQLe d₂ P :=
  fun r hr => Nat.le_trans (hP r hr) (by omega)

theorem bDegQLe_bAdd {d : Nat} : ∀ {P Q : BPoly}, bDegQLe d P → bDegQLe d Q → bDegQLe d (bAdd P Q)
  | [], _, _, hQ => hQ
  | _ :: _, [], hP, _ => hP
  | r :: rs, s :: ss, hP, hQ => by
      intro row hrow
      rcases List.mem_cons.mp hrow with rfl | hmem
      · have hr := hP r List.mem_cons_self
        have hs := hQ s List.mem_cons_self
        have := length_uAdd r s
        omega
      · exact bDegQLe_bAdd (fun x hx => hP x (List.mem_cons_of_mem r hx))
          (fun x hx => hQ x (List.mem_cons_of_mem s hx)) row hmem

theorem bDegQLe_bNeg {d : Nat} {P : BPoly} (hP : bDegQLe d P) : bDegQLe d (bNeg P) := by
  intro row hrow
  rcases List.mem_map.mp hrow with ⟨r, hr, rfl⟩
  rw [length_uNeg]
  exact hP r hr

theorem bDegQLe_bSub {d : Nat} {P Q : BPoly} (hP : bDegQLe d P) (hQ : bDegQLe d Q) :
    bDegQLe d (bSub P Q) :=
  bDegQLe_bAdd hP (bDegQLe_bNeg hQ)

theorem bDegQLe_bScale {d : Nat} (s : Int) {P : BPoly} (hP : bDegQLe d P) :
    bDegQLe d (bScale s P) := by
  intro row hrow
  rcases List.mem_map.mp hrow with ⟨r, hr, rfl⟩
  rw [length_uScale]
  exact hP r hr

theorem bDegQLe_bShiftX {d : Nat} : ∀ (k : Nat) {P : BPoly}, bDegQLe d P → bDegQLe d (bShiftX k P)
  | 0, _, hP => hP
  | k + 1, _, hP => by
      intro row hrow
      rcases List.mem_cons.mp hrow with rfl | hmem
      · simp
      · exact bDegQLe_bShiftX k hP row hmem

theorem bDegQLe_bMul {d₁ d₂ : Nat} :
    ∀ {P Q : BPoly}, bDegQLe d₁ P → bDegQLe d₂ Q → bDegQLe (d₁ + d₂ + 1) (bMul P Q)
  | [], _, _, _ => fun _ h => nomatch h
  | r :: rs, Q, hP, hQ => by
      apply bDegQLe_bAdd
      · intro row hrow
        rcases List.mem_map.mp hrow with ⟨s, hs, rfl⟩
        have hr := hP r List.mem_cons_self
        have hs' := hQ s hs
        have hlen := length_uMul r s
        omega
      · intro row hrow
        rcases List.mem_cons.mp hrow with rfl | hmem
        · simp
        · exact bDegQLe_bMul (fun x hx => hP x (List.mem_cons_of_mem r hx)) hQ row hmem

theorem length_uMul_polyXQ2_row (s : UPoly) :
    (uMul [2] s).length ≤ max s.length 1 ∧ (uMul [0, 1] s).length ≤ max (s.length + 1) 2 := by
  constructor
  · have h1 : uMul [2] s = uAdd (uScale 2 s) [0] := rfl
    rw [h1]
    have h2 := length_uAdd (uScale 2 s) [0]
    rw [length_uScale, List.length_singleton] at h2
    exact h2
  · have h1 : uMul [0, 1] s = uAdd (uScale 0 s) (0 :: uAdd (uScale 1 s) [0]) := rfl
    rw [h1]
    have h2 := length_uAdd (uScale 0 s) (0 :: uAdd (uScale 1 s) [0])
    have h3 := length_uAdd (uScale 1 s) [0]
    rw [length_uScale, List.length_singleton] at h3
    rw [length_uScale, List.length_cons] at h2
    omega

theorem bDegQLe_bMul_polyXQ2 {d : Nat} {Q : BPoly} (hQ : bDegQLe d Q) :
    bDegQLe (d + 1) (bMul polyXQ2 Q) := by
  have hexp : bMul polyXQ2 Q =
      bAdd (Q.map (uMul [2])) ([] :: bAdd (Q.map (uMul [0, 1])) [[]]) := rfl
  rw [hexp]
  apply bDegQLe_bAdd
  · intro row hrow
    rcases List.mem_map.mp hrow with ⟨s, hs, rfl⟩
    have := (length_uMul_polyXQ2_row s).1
    have := hQ s hs
    omega
  · intro row hrow
    rcases List.mem_cons.mp hrow with rfl | hmem
    · simp
    · apply bDegQLe_bAdd _ _ row hmem
      · intro r' hr'
        rcases List.mem_map.mp hr' with ⟨s, hs, rfl⟩
        have := (length_uMul_polyXQ2_row s).2
        have := hQ s hs
        omega
      · intro r' hr'
        simp at hr'
        subst hr'
        simp

theorem bDegQLe_uHomogPoly : ∀ (m : Nat) (row : UPoly), bDegQLe m (uHomogPoly m row)
  | 0, [] => fun _ h => nomatch h
  | _ + 1, [] => fun _ h => nomatch h
  | 0, c :: _ => by
      intro r hr
      simp [uHomogPoly] at hr
      subst hr; simp
  | m + 1, c :: cs => by
      simp only [uHomogPoly]
      apply bDegQLe_bAdd
      · apply bDegQLe_bShiftX
        intro r hr; simp at hr; subst hr; simp
      · exact bDegQLe_bMul_polyXQ2 (bDegQLe_uHomogPoly m cs)

theorem bDegQLe_bProjT (N : Nat) : ∀ P : BPoly, bDegQLe N (bProjT N P)
  | [] => fun _ h => nomatch h
  | r :: rs =>
      bDegQLe_bSub (bDegQLe_uHomogPoly N r) (bDegQLe_bShiftX 1 (bDegQLe_bProjT N rs))

/-! ## 6. Univariate and Bivariate Kronecker Unicity Theorems -/

theorem uPoly_all_zero_of_eval_zero {B : Int} (hB : 1 ≤ B) :
    ∀ {p : UPoly}, (∀ c ∈ p, 2 * (c.natAbs : Int) < B) → uEval p B = 0 → ∀ c ∈ p, c = 0
  | [], _, _ => fun _ h => nomatch h
  | c :: cs, hbound, heval => by
      simp only [uEval] at heval
      have hc_bd : 2 * (c.natAbs : Int) < B := hbound c List.mem_cons_self
      have hk0 : uEval cs B = 0 := by
        by_contra hk
        rcases Int.lt_trichotomy (uEval cs B) 0 with hneg | hzero | hpos
        · have hle : B * uEval cs B ≤ B * (-1) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        · exact hk hzero
        · have hge : B * 1 ≤ B * uEval cs B :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
      have hc0 : c = 0 := by rw [hk0] at heval; omega
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact hc0
      · exact uPoly_all_zero_of_eval_zero hB
          (fun x hx => hbound x (List.mem_cons_of_mem c hx)) hk0 d hmem

theorem natAbs_uEval_le {Bq : Int} (hBq : 1 ≤ Bq) :
    ∀ {d : Nat} {row : UPoly}, row.length ≤ d + 1 →
      ((uEval row Bq).natAbs : Int) ≤ uL1 row * intPowNat Bq d
  | _, [], _ => by simp [uEval, uL1]
  | 0, [c], _ => by simp [uEval, uL1, intPowNat_zero]
  | 0, _ :: _ :: _, hlen => by simp at hlen
  | d + 1, c :: cs, hlen => by
      simp only [uEval, uL1, intPowNat_succ]
      have hcs_len : cs.length ≤ d + 1 := by simp at hlen; omega
      have hih := natAbs_uEval_le hBq hcs_len
      have htri := int_natAbs_add_le c (Bq * uEval cs Bq)
      rw [int_natAbs_mul] at htri
      have hBq_abs : (Bq.natAbs : Int) = Bq := by omega
      rw [hBq_abs] at htri
      have hmul : Bq * ((uEval cs Bq).natAbs : Int) ≤ uL1 cs * (Bq * intPowNat Bq d) := by
        have h1 : Bq * ((uEval cs Bq).natAbs : Int) ≤ Bq * (uL1 cs * intPowNat Bq d) :=
          Int.mul_le_mul_of_nonneg_left hih (by omega)
        have h2 : Bq * (uL1 cs * intPowNat Bq d) = uL1 cs * (Bq * intPowNat Bq d) := by ring
        omega
      have hpow1 : 1 ≤ Bq * intPowNat Bq d := by
        simpa [intPowNat_succ] using intPowNat_pos hBq (d + 1)
      have hc_le : (c.natAbs : Int) ≤ (c.natAbs : Int) * (Bq * intPowNat Bq d) := by
        calc (c.natAbs : Int) = (c.natAbs : Int) * 1 := (mul_one _).symm
          _ ≤ (c.natAbs : Int) * (Bq * intPowNat Bq d) :=
              Int.mul_le_mul_of_nonneg_left hpow1 (Int.natCast_nonneg _)
      rw [Int.add_mul]
      omega

theorem uEval_map_eq_bEval (vx vq : Int) :
    ∀ P : BPoly, uEval (P.map (fun r => uEval r vq)) vx = bEval P vx vq
  | [] => rfl
  | r :: rs => by simp [uEval, bEval, uEval_map_eq_bEval vx vq rs]

/-- **Bivariate Kronecker Unicity:** if `1 ≤ M`, `Bq = 2 * M`, `Bx = Bq ^ (Dq + 1)`,
`deg_q(P) ≤ Dq`, `‖P‖₁ < M`, and `P(Bx, Bq) = 0`, then every integer coefficient of `P` is zero. -/
theorem bPoly_all_zero_of_kron {M : Int} (hM : 1 ≤ M) {Dq : Nat} {P : BPoly}
    (hdeg : bDegQLe Dq P) (hl1 : bL1 P < M)
    (heval : bEval P (intPowNat (2 * M) (Dq + 1)) (2 * M) = 0) :
    ∀ r ∈ P, ∀ c ∈ r, c = 0 := by
  let Bq := 2 * M
  let Bx := intPowNat Bq (Dq + 1)
  have hBq : 1 ≤ Bq := by omega
  have hBx : 1 ≤ Bx := intPowNat_pos hBq (Dq + 1)
  have hrow_l1 : ∀ r ∈ P, uL1 r < M := by
    clear heval hdeg
    induction P with
    | nil => intro _ h; nomatch h
    | cons r rs ih =>
        simp only [bL1] at hl1
        have := uL1_nonneg r
        have := bL1_nonneg rs
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hmem
        · omega
        · exact ih (by omega) s hmem
  have hQ_bound : ∀ v ∈ P.map (fun r => uEval r Bq), 2 * (v.natAbs : Int) < Bx := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨r, hr, rfl⟩
    have habs := natAbs_uEval_le hBq (hdeg r hr)
    have hrl1 : uL1 r ≤ M - 1 := by have := hrow_l1 r hr; omega
    have hpow_pos : 1 ≤ intPowNat Bq Dq := intPowNat_pos hBq Dq
    have hmul : uL1 r * intPowNat Bq Dq ≤ (M - 1) * intPowNat Bq Dq :=
      Int.mul_le_mul_of_nonneg_right hrl1 (by omega)
    have hBx_eq : Bx = 2 * ((M - 1) * intPowNat Bq Dq) + 2 * intPowNat Bq Dq := by
      change intPowNat (2 * M) (Dq + 1) = _
      rw [intPowNat_succ]
      ring
    omega
  have hQ_eval : uEval (P.map (fun r => uEval r Bq)) Bx = 0 := by
    rw [uEval_map_eq_bEval]
    exact heval
  have hQ_zero := uPoly_all_zero_of_eval_zero hBx hQ_bound hQ_eval
  intro r hr c hc
  have hr_eval : uEval r Bq = 0 := hQ_zero (uEval r Bq) (List.mem_map_of_mem hr)
  have hr_c_bound : ∀ d ∈ r, 2 * (d.natAbs : Int) < Bq := by
    have hrl1 := hrow_l1 r hr
    have hle : ∀ d ∈ r, (d.natAbs : Int) ≤ uL1 r := by
      clear * -
      induction r with
      | nil => intro _ h; nomatch h
      | cons a as ih =>
          intro d hd
          simp only [uL1]
          have := uL1_nonneg as
          rcases List.mem_cons.mp hd with rfl | hmem
          · omega
          · have := ih d hmem; omega
    intro d hd
    have := hle d hd
    omega
  exact uPoly_all_zero_of_eval_zero hBq hr_c_bound hr_eval c hc

theorem bEvalRing_eq_zero_of_kron (R : Type*) [Ring R] (x q : R)
    {M : Int} (hM : 1 ≤ M) {Dq : Nat} {P : BPoly}
    (hdeg : bDegQLe Dq P) (hl1 : bL1 P < M)
    (heval : bEval P (intPowNat (2 * M) (Dq + 1)) (2 * M) = 0) :
    bEvalRing R x q P = 0 :=
  bEvalRing_eq_zero_of_all_zero R x q (bPoly_all_zero_of_kron hM hdeg hl1 heval)

end Dixmier2D
