/-
Copyright 2026 Tyler Wildberger.
Clean-room Lean 4.36.0 construction of the single-variable localized second Weyl algebra
`WeylLoc K = A_2(K)[x⁻¹]` via `RingQuot`, its faithful representation on `ℤ × ℕ → K` certifying
`X + X ≠ 0`, and the pure-kernel Kronecker bridge for the localized involution `τ̃`.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Dixmier2D.WeylQuad
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.RingQuot

@[expose] public section

namespace Dixmier2D

/-! ## 1. Presentation of `WeylLoc K = A_2(K)[x⁻¹]` via `RingQuot` -/

/-- Defining relations of `A_2(K)[x⁻¹]` on the five generators
`(0 : X, 1 : X⁻¹, 2 : Q, 3 : P, 4 : Z)` of `FreeAlgebra K (Fin 5)`. -/
inductive LocRel (K : Type*) [CommRing K] :
    FreeAlgebra K (Fin 5) → FreeAlgebra K (Fin 5) → Prop
  | x_mul_xInv :
      LocRel K (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1) 1
  | xInv_mul_x :
      LocRel K (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0) 1
  | x_mul_q :
      LocRel K (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 2)
        (FreeAlgebra.ι K 2 * FreeAlgebra.ι K 0)
  | p_mul_z :
      LocRel K (FreeAlgebra.ι K 3 * FreeAlgebra.ι K 4)
        (FreeAlgebra.ι K 4 * FreeAlgebra.ι K 3)
  | p_mul_q :
      LocRel K (FreeAlgebra.ι K 3 * FreeAlgebra.ι K 2)
        (FreeAlgebra.ι K 2 * FreeAlgebra.ι K 3)
  | z_mul_x :
      LocRel K (FreeAlgebra.ι K 4 * FreeAlgebra.ι K 0)
        (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 4)
  | p_mul_x :
      LocRel K (FreeAlgebra.ι K 3 * FreeAlgebra.ι K 0)
        (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 3 + 1)
  | z_mul_q :
      LocRel K (FreeAlgebra.ι K 4 * FreeAlgebra.ι K 2)
        (FreeAlgebra.ι K 2 * FreeAlgebra.ι K 4 + 1)

/-- The single-variable localized second Weyl algebra `A_2(K)[x⁻¹]`. -/
def WeylLoc (K : Type*) [CommRing K] : Type _ :=
  RingQuot (LocRel K)

namespace WeylLoc

instance (K : Type*) [CommRing K] : Ring (WeylLoc K) :=
  inferInstanceAs (Ring (RingQuot (LocRel K)))

instance (K : Type*) [CommRing K] : Algebra K (WeylLoc K) :=
  inferInstanceAs (Algebra K (RingQuot (LocRel K)))

section Basic

variable (K : Type*) [CommRing K]

noncomputable def mkAlgHom : FreeAlgebra K (Fin 5) →ₐ[K] WeylLoc K :=
  RingQuot.mkAlgHom K (LocRel K)

noncomputable def gen (i : Fin 5) : WeylLoc K :=
  mkAlgHom K (FreeAlgebra.ι K i)

noncomputable def X : WeylLoc K := gen K 0
noncomputable def XInv : WeylLoc K := gen K 1
noncomputable def Q : WeylLoc K := gen K 2
noncomputable def P : WeylLoc K := gen K 3
noncomputable def Z : WeylLoc K := gen K 4

theorem X_mul_XInv : X K * XInv K = 1 := by
  change RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 0) *
    RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 1) = 1
  rw [← map_mul, RingQuot.mkAlgHom_rel K LocRel.x_mul_xInv, map_one]

theorem XInv_mul_X : XInv K * X K = 1 := by
  change RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 1) *
    RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 0) = 1
  rw [← map_mul, RingQuot.mkAlgHom_rel K LocRel.xInv_mul_x, map_one]

theorem X_mul_Q : X K * Q K = Q K * X K := by
  change RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 0) *
    RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 2) = _
  rw [← map_mul, RingQuot.mkAlgHom_rel K LocRel.x_mul_q, map_mul]
  rfl

theorem P_mul_Z : P K * Z K = Z K * P K := by
  change RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 3) *
    RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 4) = _
  rw [← map_mul, RingQuot.mkAlgHom_rel K LocRel.p_mul_z, map_mul]
  rfl

theorem P_mul_Q : P K * Q K = Q K * P K := by
  change RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 3) *
    RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 2) = _
  rw [← map_mul, RingQuot.mkAlgHom_rel K LocRel.p_mul_q, map_mul]
  rfl

theorem Z_mul_X : Z K * X K = X K * Z K := by
  change RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 4) *
    RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 0) = _
  rw [← map_mul, RingQuot.mkAlgHom_rel K LocRel.z_mul_x, map_mul]
  rfl

theorem P_mul_X : P K * X K = X K * P K + 1 := by
  change RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 3) *
    RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 0) = _
  rw [← map_mul, RingQuot.mkAlgHom_rel K LocRel.p_mul_x, map_add, map_mul, map_one]
  rfl

theorem Z_mul_Q : Z K * Q K = Q K * Z K + 1 := by
  change RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 4) *
    RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 2) = _
  rw [← map_mul, RingQuot.mkAlgHom_rel K LocRel.z_mul_q, map_add, map_mul, map_one]
  rfl

/-- Canonical `WeylQuadruple` inside `WeylLoc K`. -/
noncomputable def weylQuad : WeylQuadruple (WeylLoc K) where
  X := X K
  Q := Q K
  P := P K
  Z := Z K
  hXQ := X_mul_Q K
  hPZ := P_mul_Z K
  hPQ := P_mul_Q K
  hZX := Z_mul_X K
  hPX := P_mul_X K
  hZQ := Z_mul_Q K

def fin5Map {B : Type*} (x xInv q p z : B) : Fin 5 → B
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => xInv
  | ⟨2, _⟩ => q
  | ⟨3, _⟩ => p
  | ⟨_ + 4, _⟩ => z

/-- Universal lifting out of `WeylLoc K` into any `K`-algebra `B`. -/
noncomputable def lift {B : Type*} [Ring B] [Algebra K B]
    (x xInv q p z : B)
    (hxx : x * xInv = 1) (hxx' : xInv * x = 1)
    (hxq : x * q = q * x) (hpz : p * z = z * p)
    (hpq : p * q = q * p) (hzx : z * x = x * z)
    (hpx : p * x = x * p + 1) (hzq : z * q = q * z + 1) :
    WeylLoc K →ₐ[K] B := by
  let φ : FreeAlgebra K (Fin 5) →ₐ[K] B := FreeAlgebra.lift K (fin5Map x xInv q p z)
  refine RingQuot.liftAlgHom K ⟨φ, ?_⟩
  intro a b hrel
  cases hrel <;>
    simp [φ, fin5Map, map_mul, map_add, map_one, hxx, hxx', hxq, hpz, hpq, hzx, hpx, hzq]

@[simp]
theorem lift_X {B : Type*} [Ring B] [Algebra K B]
    (x xInv q p z : B) (hxx : x * xInv = 1) (hxx' : xInv * x = 1)
    (hxq : x * q = q * x) (hpz : p * z = z * p) (hpq : p * q = q * p) (hzx : z * x = x * z)
    (hpx : p * x = x * p + 1) (hzq : z * q = q * z + 1) :
    lift K x xInv q p z hxx hxx' hxq hpz hpq hzx hpx hzq (X K) = x := by
  change RingQuot.liftAlgHom K _ (RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 0)) = x
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply (fin5Map x xInv q p z) 0

@[simp]
theorem lift_XInv {B : Type*} [Ring B] [Algebra K B]
    (x xInv q p z : B) (hxx : x * xInv = 1) (hxx' : xInv * x = 1)
    (hxq : x * q = q * x) (hpz : p * z = z * p) (hpq : p * q = q * p) (hzx : z * x = x * z)
    (hpx : p * x = x * p + 1) (hzq : z * q = q * z + 1) :
    lift K x xInv q p z hxx hxx' hxq hpz hpq hzx hpx hzq (XInv K) = xInv := by
  change RingQuot.liftAlgHom K _ (RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 1)) = xInv
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply (fin5Map x xInv q p z) 1

@[simp]
theorem lift_Q {B : Type*} [Ring B] [Algebra K B]
    (x xInv q p z : B) (hxx : x * xInv = 1) (hxx' : xInv * x = 1)
    (hxq : x * q = q * x) (hpz : p * z = z * p) (hpq : p * q = q * p) (hzx : z * x = x * z)
    (hpx : p * x = x * p + 1) (hzq : z * q = q * z + 1) :
    lift K x xInv q p z hxx hxx' hxq hpz hpq hzx hpx hzq (Q K) = q := by
  change RingQuot.liftAlgHom K _ (RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 2)) = q
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply (fin5Map x xInv q p z) 2

@[simp]
theorem lift_P {B : Type*} [Ring B] [Algebra K B]
    (x xInv q p z : B) (hxx : x * xInv = 1) (hxx' : xInv * x = 1)
    (hxq : x * q = q * x) (hpz : p * z = z * p) (hpq : p * q = q * p) (hzx : z * x = x * z)
    (hpx : p * x = x * p + 1) (hzq : z * q = q * z + 1) :
    lift K x xInv q p z hxx hxx' hxq hpz hpq hzx hpx hzq (P K) = p := by
  change RingQuot.liftAlgHom K _ (RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 3)) = p
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply (fin5Map x xInv q p z) 3

@[simp]
theorem lift_Z {B : Type*} [Ring B] [Algebra K B]
    (x xInv q p z : B) (hxx : x * xInv = 1) (hxx' : xInv * x = 1)
    (hxq : x * q = q * x) (hpz : p * z = z * p) (hpq : p * q = q * p) (hzx : z * x = x * z)
    (hpx : p * x = x * p + 1) (hzq : z * q = q * z + 1) :
    lift K x xInv q p z hxx hxx' hxq hpz hpq hzx hpx hzq (Z K) = z := by
  change RingQuot.liftAlgHom K _ (RingQuot.mkAlgHom K (LocRel K) (FreeAlgebra.ι K 4)) = z
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply (fin5Map x xInv q p z) 4

/-! ### Derived Commutation Rules Involving `XInv` -/

theorem XInv_mul_Q : XInv K * Q K = Q K * XInv K := by
  calc XInv K * Q K = XInv K * Q K * (X K * XInv K) := by rw [X_mul_XInv, mul_one]
    _ = XInv K * (Q K * X K) * XInv K := by simp only [mul_assoc]
    _ = XInv K * (X K * Q K) * XInv K := by rw [X_mul_Q]
    _ = (XInv K * X K) * Q K * XInv K := by simp only [mul_assoc]
    _ = Q K * XInv K := by rw [XInv_mul_X, one_mul]

theorem XInv_mul_Z : XInv K * Z K = Z K * XInv K := by
  calc XInv K * Z K = XInv K * Z K * (X K * XInv K) := by rw [X_mul_XInv, mul_one]
    _ = XInv K * (Z K * X K) * XInv K := by simp only [mul_assoc]
    _ = XInv K * (X K * Z K) * XInv K := by rw [Z_mul_X]
    _ = (XInv K * X K) * Z K * XInv K := by simp only [mul_assoc]
    _ = Z K * XInv K := by rw [XInv_mul_X, one_mul]

theorem X_mul_XInv_comm : X K * XInv K = XInv K * X K := by
  rw [X_mul_XInv, XInv_mul_X]

theorem P_mul_XInv : P K * XInv K = XInv K * P K - XInv K * XInv K := by
  have h1 : X K * P K = P K * X K - 1 := by
    rw [P_mul_X]; abel
  calc P K * XInv K = (XInv K * X K) * P K * XInv K := by rw [XInv_mul_X, one_mul]
    _ = XInv K * (X K * P K) * XInv K := by simp only [mul_assoc]
    _ = XInv K * (P K * X K - 1) * XInv K := by rw [h1]
    _ = XInv K * P K * (X K * XInv K) - XInv K * XInv K := by
          simp only [mul_sub, sub_mul, mul_one, mul_assoc]
    _ = XInv K * P K - XInv K * XInv K := by rw [X_mul_XInv, mul_one]

theorem P_mul_XInv_pow : ∀ k : Nat,
    P K * (XInv K) ^ k = (XInv K) ^ k * P K - (k : WeylLoc K) * (XInv K) ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, ← mul_assoc, P_mul_XInv_pow k, sub_mul, mul_assoc ((XInv K) ^ k) (P K),
        P_mul_XInv, mul_sub, ← mul_assoc ((XInv K) ^ k) (XInv K) (P K), ← pow_succ,
        ← mul_assoc ((XInv K) ^ k) (XInv K) (XInv K), ← pow_succ, ← pow_succ,
        mul_assoc (k : WeylLoc K), ← pow_succ, Nat.cast_succ, add_mul, one_mul]
      abel

theorem X_pow_mul_XInv_pow : ∀ k : Nat, (X K) ^ k * (XInv K) ^ k = 1
  | 0 => by simp
  | k + 1 => by
      calc (X K) ^ (k + 1) * (XInv K) ^ (k + 1)
          = (X K) ^ k * ((X K * XInv K) * (XInv K) ^ k) := by
              rw [pow_succ, pow_succ']; simp only [mul_assoc]
        _ = (X K) ^ k * (XInv K) ^ k := by rw [X_mul_XInv, one_mul]
        _ = 1 := X_pow_mul_XInv_pow k

theorem XInv_pow_mul_X_pow : ∀ k : Nat, (XInv K) ^ k * (X K) ^ k = 1
  | 0 => by simp
  | k + 1 => by
      calc (XInv K) ^ (k + 1) * (X K) ^ (k + 1)
          = (XInv K) ^ k * ((XInv K * X K) * (X K) ^ k) := by
              rw [pow_succ, pow_succ']; simp only [mul_assoc]
        _ = (XInv K) ^ k * (X K) ^ k := by rw [XInv_mul_X, one_mul]
        _ = 1 := XInv_pow_mul_X_pow k

theorem X_pow_mul_XInv_pow_sub {m k : Nat} (h : k ≤ m) :
    (X K) ^ m * (XInv K) ^ k = (X K) ^ (m - k) := by
  have hm : m = (m - k) + k := (Nat.sub_add_cancel h).symm
  conv_lhs => rw [hm, pow_add]
  rw [mul_assoc, X_pow_mul_XInv_pow, mul_one]

theorem commute_XInv_bEvalRing (f : BPoly) :
    XInv K * bEvalRing (WeylLoc K) (X K) (Q K) f =
      bEvalRing (WeylLoc K) (X K) (Q K) f * XInv K := by
  calc XInv K * bEvalRing (WeylLoc K) (X K) (Q K) f
      = XInv K * bEvalRing (WeylLoc K) (X K) (Q K) f * (X K * XInv K) := by
          rw [X_mul_XInv, mul_one]
    _ = XInv K * (bEvalRing (WeylLoc K) (X K) (Q K) f * X K) * XInv K := by
          simp only [mul_assoc]
    _ = XInv K * (X K * bEvalRing (WeylLoc K) (X K) (Q K) f) * XInv K := by
          rw [commute_x_bEvalRing_of_comm (WeylLoc K) (X_mul_Q K) f]
    _ = (XInv K * X K) * bEvalRing (WeylLoc K) (X K) (Q K) f * XInv K := by
          simp only [mul_assoc]
    _ = bEvalRing (WeylLoc K) (X K) (Q K) f * XInv K := by rw [XInv_mul_X, one_mul]

theorem commute_XInv_pow_bEvalRing (k : Nat) (f : BPoly) :
    (XInv K) ^ k * bEvalRing (WeylLoc K) (X K) (Q K) f =
      bEvalRing (WeylLoc K) (X K) (Q K) f * (XInv K) ^ k :=
  (Commute.pow_left (commute_XInv_bEvalRing K f) k).eq

theorem commute_X_pow_bEvalRing (k : Nat) (f : BPoly) :
    (X K) ^ k * bEvalRing (WeylLoc K) (X K) (Q K) f =
      bEvalRing (WeylLoc K) (X K) (Q K) f * (X K) ^ k :=
  (Commute.pow_left (commute_x_bEvalRing_of_comm (WeylLoc K) (X_mul_Q K) f) k).eq

theorem commute_Q_bEvalRing :
    ∀ f : BPoly,
      Q K * bEvalRing (WeylLoc K) (X K) (Q K) f =
        bEvalRing (WeylLoc K) (X K) (Q K) f * Q K
  | [] => by simp [bEvalRing]
  | r :: rs => by
      simp only [bEvalRing, mul_add, add_mul]
      congr 1
      · exact commute_t_uEvalRing (WeylLoc K) (Q K) r
      · rw [← mul_assoc, ← X_mul_Q K, mul_assoc, commute_Q_bEvalRing rs, mul_assoc]

theorem algHom_bEvalRing {B : Type*} [Ring B] [Algebra K B]
    (φ : WeylLoc K →ₐ[K] B) (x q : WeylLoc K) :
    ∀ f : BPoly, φ (bEvalRing (WeylLoc K) x q f) = bEvalRing B (φ x) (φ q) f := by
  have hu : ∀ (t : WeylLoc K) (r : UPoly),
      φ (uEvalRing (WeylLoc K) t r) = uEvalRing B (φ t) r := by
    intro t r
    induction r with
    | nil => simp [uEvalRing]
    | cons c cs ih => simp [uEvalRing, ih]
  intro f
  induction f with
  | nil => simp [bEvalRing]
  | cons r rs ih => simp [bEvalRing, hu, ih]

end Basic

/-! ## 2. Faithful Non-Triviality Representation on `ℤ × ℕ → K` (`X + X ≠ 0`) -/

section NonTrivial

variable (K : Type*) [Field K] [CharZero K]

private def opX : Module.End K (ℤ × ℕ → K) where
  toFun f p := f (p.1 - 1, p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def opXInv : Module.End K (ℤ × ℕ → K) where
  toFun f p := f (p.1 + 1, p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def opQ : Module.End K (ℤ × ℕ → K) where
  toFun f p := if p.2 = 0 then 0 else f (p.1, p.2 - 1)
  map_add' f g := by ext ⟨i, j⟩; cases j <;> simp
  map_smul' c f := by ext ⟨i, j⟩; cases j <;> simp

private def opP : Module.End K (ℤ × ℕ → K) where
  toFun f p := ((p.1 + 1 : ℤ) : K) * f (p.1 + 1, p.2)
  map_add' f g := by ext ⟨i, j⟩; simp [mul_add]
  map_smul' c f := by ext ⟨i, j⟩; simp [mul_left_comm]

private def opZ : Module.End K (ℤ × ℕ → K) where
  toFun f p := ((p.2 + 1 : ℕ) : K) * f (p.1, p.2 + 1)
  map_add' f g := by ext ⟨i, j⟩; simp [mul_add]
  map_smul' c f := by ext ⟨i, j⟩; simp [mul_left_comm]

private noncomputable def actLoc : WeylLoc K →ₐ[K] Module.End K (ℤ × ℕ → K) :=
  lift K (opX K) (opXInv K) (opQ K) (opP K) (opZ K)
    (by ext f ⟨i, j⟩
        change (opX K) ((opXInv K) f) (i, j) = f (i, j)
        simp [opX, opXInv])
    (by ext f ⟨i, j⟩
        change (opXInv K) ((opX K) f) (i, j) = f (i, j)
        simp [opX, opXInv])
    (by ext f ⟨i, j⟩; cases j <;> rfl)
    (by ext f ⟨i, j⟩
        change (opP K) ((opZ K) f) (i, j) = (opZ K) ((opP K) f) (i, j)
        dsimp [opP, opZ]
        ring)
    (by ext f ⟨i, j⟩
        change (opP K) ((opQ K) f) (i, j) = (opQ K) ((opP K) f) (i, j)
        cases j <;> simp [opP, opQ])
    (by ext f ⟨i, j⟩; rfl)
    (by ext f ⟨i, j⟩
        change (opP K) ((opX K) f) (i, j) = (opX K) ((opP K) f) (i, j) + f (i, j)
        dsimp [opP, opX]
        have h1 : (i + 1) - 1 = i := by omega
        have h2 : (i - 1) + 1 = i := by omega
        rw [h1, h2]; push_cast; ring)
    (by ext f ⟨i, j⟩
        change (opZ K) ((opQ K) f) (i, j) = (opQ K) ((opZ K) f) (i, j) + f (i, j)
        cases j with
        | zero =>
            simp [opZ, opQ]
        | succ k =>
            dsimp [opZ, opQ]
            push_cast; ring)

/-- In `WeylLoc K` over any characteristic-zero field `K`, `X + X ≠ 0`. -/
theorem X_add_X_ne_zero : X K + X K ≠ 0 := by
  intro hzero
  have hact := congrArg
    (fun u => actLoc K u (fun p => if p = (0, 0) then (1 : K) else 0) (1, 0)) hzero
  simp only [map_add, map_zero, actLoc, lift_X, LinearMap.add_apply, LinearMap.zero_apply,
    opX] at hact
  change (if ((1 : ℤ) - 1, (0 : ℕ)) = (0, 0) then (1 : K) else 0) +
         (if ((1 : ℤ) - 1, (0 : ℕ)) = (0, 0) then (1 : K) else 0) = 0 at hact
  simp only [sub_self, ite_true] at hact
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  simp [one_add_one_eq_two] at hact

end NonTrivial

/-! ## 3. Localized Involution `τ̃` and 6-Slot Projective Invariance Kronecker Bridge -/

section Involution

/-- Polynomial equation (25) characterizing `[τ̃(P), τ̃(Z)] = 0` in `WeylLoc K`:
`x^2 ∂_x A_z - 6 x A_z + 2 ∂_q A_z + ∂_q A_p = 0`. -/
def tauWeylPoly (tAp tAz : BPoly) : BPoly :=
  bAdd (bSub (bShiftX 2 (bDerivX tAz)) (bScale 6 (bShiftX 1 tAz)))
       (bAdd (bScale 2 (bDerivQ tAz)) (bDerivQ tAp))

/-- Precomputed powers of `vx` used in `checkTauFixes` to avoid repeated big-int exponentiation. -/
structure VxPows where
  x1 : Int
  x2 : Int
  x4 : Int
  x6 : Int
  x7 : Int
  x8 : Int
  x9 : Int
  x10 : Int
  x16 : Int
  x22 : Int
  x24 : Int
  x26 : Int
  x30 : Int
  x32 : Int
  x38 : Int

def mkVxPows (vx : Int) : VxPows :=
  let x2 := vx * vx
  let x4 := x2 * x2
  let x6 := x4 * x2
  let x7 := x6 * vx
  let x8 := x4 * x4
  let x9 := x8 * vx
  let x10 := x8 * x2
  let x16 := x8 * x8
  let x22 := x16 * x6
  let x24 := x16 * x8
  let x26 := x24 * x2
  let x30 := x24 * x6
  let x32 := x16 * x16
  let x38 := x32 * x6
  { x1 := vx, x2, x4, x6, x7, x8, x9, x10, x16, x22, x24, x26, x30, x32, x38 }

theorem mkVxPows_spec (vx : Int) :
    let xp := mkVxPows vx
    xp.x1 = vx ^ 1 ∧ xp.x2 = vx ^ 2 ∧ xp.x4 = vx ^ 4 ∧ xp.x6 = vx ^ 6 ∧
    xp.x7 = vx ^ 7 ∧ xp.x8 = vx ^ 8 ∧ xp.x9 = vx ^ 9 ∧ xp.x10 = vx ^ 10 ∧
    xp.x16 = vx ^ 16 ∧ xp.x22 = vx ^ 22 ∧ xp.x24 = vx ^ 24 ∧ xp.x26 = vx ^ 26 ∧
    xp.x30 = vx ^ 30 ∧ xp.x32 = vx ^ 32 ∧ xp.x38 = vx ^ 38 := by
  dsimp only [mkVxPows]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
    by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Fast integer check of the 6 projective `τ̃`-invariance slot polynomials `s20..s00` at `(vx, vq)`. -/
def checkTauFixes (D_tau : Int) (jAp jAz : Jet2) (vx vq : Int) (xp : VxPows)
    (A : QuadOpData) (jA : OpJet) : Bool :=
  let ta20 := bProjTEval 22 A.a20 vx vq
  let ta11 := bProjTEval 22 A.a11 vx vq
  let ta02 := bProjTEval 22 A.a02 vx vq
  let ta10 := bProjTEval 22 A.a10 vx vq
  let ta01 := bProjTEval 22 A.a01 vx vq
  let ta00 := bProjTEval 22 A.a00 vx vq
  let g20 := (-D_tau) * (xp.x8 * jAp.dx - 8 * xp.x7 * jAp.v) -
             2 * D_tau * xp.x6 * jAp.dq + jAp.v * jAp.v
  let g11 := (-D_tau) * (xp.x10 * jAz.dx - 6 * xp.x9 * jAz.v) -
             2 * D_tau * xp.x8 * jAz.dq + xp.x2 * jAp.v * jAz.v
  let g02 := D_tau * xp.x10 * jAz.dq + xp.x4 * jAz.v * jAz.v
  let s20 := ta20 - xp.x22 * jA.j20.v
  let s11 := 4 * ta20 - xp.x2 * ta11 - xp.x24 * jA.j11.v
  let s02 := 4 * ta20 - 2 * xp.x2 * ta11 + xp.x4 * ta02 - xp.x26 * jA.j02.v
  let s10 := (-2) * jAp.v * ta20 - xp.x2 * jAz.v * ta11 -
             D_tau * xp.x8 * ta10 - D_tau * xp.x30 * jA.j10.v
  let s01 := ((-4) * D_tau * xp.x7 - 4 * jAp.v) * ta20 +
             xp.x2 * (jAp.v - 2 * jAz.v) * ta11 + 2 * xp.x4 * jAz.v * ta02 -
             2 * D_tau * xp.x8 * ta10 + D_tau * xp.x10 * ta01 - D_tau * xp.x32 * jA.j01.v
  let s00 := g20 * ta20 + g11 * ta11 + g02 * ta02 +
             D_tau * xp.x8 * jAp.v * ta10 + D_tau * xp.x10 * jAz.v * ta01 +
             D_tau * D_tau * xp.x16 * ta00 - D_tau * D_tau * xp.x38 * jA.j00.v
  (s20 == 0) && (s11 == 0) && (s02 == 0) && (s10 == 0) && (s01 == 0) && (s00 == 0)

def tauBoundSmall : Int := intPowNat (intPowNat 2 45) 4  -- 2^180

def checkTauDataBounded (D_tau : Int) (tAp tAz : BPoly) : Bool :=
  let jAp := mkPolyJet2 tAp
  let jAz := mkPolyJet2 tAz
  decide (D_tau ≠ 0) && decide ((D_tau.natAbs : Int) ≤ tauBoundSmall) &&
  bDegQLeBool 6 jAp.v && decide (bL1 jAp.v ≤ tauBoundSmall) &&
  bDegQLeBool 6 jAp.dx && decide (bL1 jAp.dx ≤ tauBoundSmall) &&
  bDegQLeBool 6 jAp.dq && decide (bL1 jAp.dq ≤ tauBoundSmall) &&
  bDegQLeBool 6 jAz.v && decide (bL1 jAz.v ≤ tauBoundSmall) &&
  bDegQLeBool 6 jAz.dx && decide (bL1 jAz.dx ≤ tauBoundSmall) &&
  bDegQLeBool 6 jAz.dq && decide (bL1 jAz.dq ≤ tauBoundSmall)

structure TauDataBounded (D_tau : Int) (tAp tAz : BPoly) : Prop where
  d_ne : D_tau ≠ 0
  d_bd : (D_tau.natAbs : Int) ≤ tauBoundSmall
  ap_dv : bDegQLe 6 tAp
  ap_lv : bL1 tAp ≤ tauBoundSmall
  ap_ddx : bDegQLe 6 (bDerivX tAp)
  ap_ldx : bL1 (bDerivX tAp) ≤ tauBoundSmall
  ap_ddq : bDegQLe 6 (bDerivQ tAp)
  ap_ldq : bL1 (bDerivQ tAp) ≤ tauBoundSmall
  az_dv : bDegQLe 6 tAz
  az_lv : bL1 tAz ≤ tauBoundSmall
  az_ddx : bDegQLe 6 (bDerivX tAz)
  az_ldx : bL1 (bDerivX tAz) ≤ tauBoundSmall
  az_ddq : bDegQLe 6 (bDerivQ tAz)
  az_ldq : bL1 (bDerivQ tAz) ≤ tauBoundSmall

theorem tauDataBounded_of_bool {D_tau : Int} {tAp tAz : BPoly}
    (h : checkTauDataBounded D_tau tAp tAz = true) : TauDataBounded D_tau tAp tAz := by
  unfold checkTauDataBounded at h
  simp only [mkPolyJet2, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2,
    bDegQLe_of_bool h3, of_decide_eq_true h4,
    bDegQLe_of_bool h5, of_decide_eq_true h6,
    bDegQLe_of_bool h7, of_decide_eq_true h8,
    bDegQLe_of_bool h9, of_decide_eq_true h10,
    bDegQLe_of_bool h11, of_decide_eq_true h12,
    bDegQLe_of_bool h13, of_decide_eq_true h14⟩

/-- The six cleared polynomial slots `s20..s00 ∈ ℤ[x, q]` for `τ̃(A) = A`. -/
structure TauFixPolys where
  s20 : BPoly
  s11 : BPoly
  s02 : BPoly
  s10 : BPoly
  s01 : BPoly
  s00 : BPoly

def mkGamma20 (D_tau : Int) (tAp : BPoly) : BPoly :=
  bAdd (bSub (bScale (-D_tau) (bSub (bShiftX 8 (bDerivX tAp)) (bScale 8 (bShiftX 7 tAp))))
             (bScale (2 * D_tau) (bShiftX 6 (bDerivQ tAp))))
       (bMul tAp tAp)

def mkGamma11 (D_tau : Int) (tAp tAz : BPoly) : BPoly :=
  bAdd (bSub (bScale (-D_tau) (bSub (bShiftX 10 (bDerivX tAz)) (bScale 6 (bShiftX 9 tAz))))
             (bScale (2 * D_tau) (bShiftX 8 (bDerivQ tAz))))
       (bShiftX 2 (bMul tAp tAz))

def mkGamma02 (D_tau : Int) (tAz : BPoly) : BPoly :=
  bAdd (bScale D_tau (bShiftX 10 (bDerivQ tAz)))
       (bShiftX 4 (bMul tAz tAz))

def mkTauFixPolys (D_tau : Int) (tAp tAz : BPoly) (A : QuadOpData) : TauFixPolys :=
  let ta20 := bProjT 22 A.a20
  let ta11 := bProjT 22 A.a11
  let ta02 := bProjT 22 A.a02
  let ta10 := bProjT 22 A.a10
  let ta01 := bProjT 22 A.a01
  let ta00 := bProjT 22 A.a00
  let g20 := mkGamma20 D_tau tAp
  let g11 := mkGamma11 D_tau tAp tAz
  let g02 := mkGamma02 D_tau tAz
  { s20 := bSub ta20 (bShiftX 22 A.a20)
    s11 := bSub (bSub (bScale 4 ta20) (bShiftX 2 ta11)) (bShiftX 24 A.a11)
    s02 := bSub (bAdd (bSub (bScale 4 ta20) (bScale 2 (bShiftX 2 ta11))) (bShiftX 4 ta02))
                (bShiftX 26 A.a02)
    s10 := bSub (bSub (bSub (bScale (-2) (bMul tAp ta20)) (bShiftX 2 (bMul tAz ta11)))
                      (bScale D_tau (bShiftX 8 ta10)))
                (bScale D_tau (bShiftX 30 A.a10))
    s01 := bSub (bAdd (bSub (bAdd (bAdd (bMul (bAdd (bShiftX 7 (bConst (-4 * D_tau))) (bScale (-4) tAp)) ta20)
                                        (bShiftX 2 (bMul (bSub tAp (bScale 2 tAz)) ta11)))
                                  (bScale 2 (bShiftX 4 (bMul tAz ta02))))
                            (bScale (2 * D_tau) (bShiftX 8 ta10)))
                      (bScale D_tau (bShiftX 10 ta01)))
                (bScale D_tau (bShiftX 32 A.a01))
    s00 := bSub (bAdd (bAdd (bAdd (bAdd (bAdd (bMul g20 ta20) (bMul g11 ta11)) (bMul g02 ta02))
                                  (bScale D_tau (bShiftX 8 (bMul tAp ta10))))
                            (bScale D_tau (bShiftX 10 (bMul tAz ta01))))
                      (bScale (D_tau * D_tau) (bShiftX 16 ta00)))
                (bScale (D_tau * D_tau) (bShiftX 38 A.a00)) }

/-! ### Commutative Subring `K[X, X⁻¹, Q]` Inside `WeylLoc K` -/

inductive InXQ (K : Type*) [Field K] : WeylLoc K → Prop
  | zero : InXQ K 0
  | one : InXQ K 1
  | algMap (r : K) : InXQ K (algebraMap K (WeylLoc K) r)
  | intCast (z : Int) : InXQ K (z : WeylLoc K)
  | natCast (n : Nat) : InXQ K (n : WeylLoc K)
  | x : InXQ K (X K)
  | xInv : InXQ K (XInv K)
  | q : InXQ K (Q K)
  | ev (f : BPoly) : InXQ K (bEvalRing (WeylLoc K) (X K) (Q K) f)
  | neg {a} : InXQ K a → InXQ K (-a)
  | add {a b} : InXQ K a → InXQ K b → InXQ K (a + b)
  | sub {a b} : InXQ K a → InXQ K b → InXQ K (a - b)
  | mul {a b} : InXQ K a → InXQ K b → InXQ K (a * b)
  | pow {a} (k : Nat) : InXQ K a → InXQ K (a ^ k)

namespace InXQ

variable {K : Type*} [Field K]

theorem comm_X {a : WeylLoc K} (ha : InXQ K a) : Commute a (X K) := by
  induction ha with
  | zero => exact Commute.zero_left _
  | one => exact Commute.one_left _
  | algMap r => exact Algebra.commutes r (X K)
  | intCast z => exact Int.cast_commute z (X K)
  | natCast n => exact Nat.cast_commute n (X K)
  | x => exact Commute.refl _
  | xInv => exact (X_mul_XInv_comm K).symm
  | q => exact (X_mul_Q K).symm
  | ev f => exact (commute_x_bEvalRing_of_comm (WeylLoc K) (X_mul_Q K) f).symm
  | neg _ ih => exact ih.neg_left
  | add _ _ ih1 ih2 => exact ih1.add_left ih2
  | sub _ _ ih1 ih2 => exact ih1.sub_left ih2
  | mul _ _ ih1 ih2 => exact ih1.mul_left ih2
  | pow k _ ih => exact ih.pow_left k

theorem comm_XInv {a : WeylLoc K} (ha : InXQ K a) : Commute a (XInv K) := by
  induction ha with
  | zero => exact Commute.zero_left _
  | one => exact Commute.one_left _
  | algMap r => exact Algebra.commutes r (XInv K)
  | intCast z => exact Int.cast_commute z (XInv K)
  | natCast n => exact Nat.cast_commute n (XInv K)
  | x => exact X_mul_XInv_comm K
  | xInv => exact Commute.refl _
  | q => exact (XInv_mul_Q K).symm
  | ev f => exact (commute_XInv_bEvalRing K f).symm
  | neg _ ih => exact ih.neg_left
  | add _ _ ih1 ih2 => exact ih1.add_left ih2
  | sub _ _ ih1 ih2 => exact ih1.sub_left ih2
  | mul _ _ ih1 ih2 => exact ih1.mul_left ih2
  | pow k _ ih => exact ih.pow_left k

theorem comm_Q {a : WeylLoc K} (ha : InXQ K a) : Commute a (Q K) := by
  induction ha with
  | zero => exact Commute.zero_left _
  | one => exact Commute.one_left _
  | algMap r => exact Algebra.commutes r (Q K)
  | intCast z => exact Int.cast_commute z (Q K)
  | natCast n => exact Nat.cast_commute n (Q K)
  | x => exact X_mul_Q K
  | xInv => exact XInv_mul_Q K
  | q => exact Commute.refl _
  | ev f => exact (commute_Q_bEvalRing K f).symm
  | neg _ ih => exact ih.neg_left
  | add _ _ ih1 ih2 => exact ih1.add_left ih2
  | sub _ _ ih1 ih2 => exact ih1.sub_left ih2
  | mul _ _ ih1 ih2 => exact ih1.mul_left ih2
  | pow k _ ih => exact ih.pow_left k

theorem comm_ev {a : WeylLoc K} (ha : InXQ K a) (f : BPoly) :
    Commute a (bEvalRing (WeylLoc K) (X K) (Q K) f) := by
  induction ha with
  | zero => exact Commute.zero_left _
  | one => exact Commute.one_left _
  | algMap r => exact Algebra.commutes r _
  | intCast z => exact Int.cast_commute z _
  | natCast n => exact Nat.cast_commute n _
  | x => exact commute_x_bEvalRing_of_comm (WeylLoc K) (X_mul_Q K) f
  | xInv => exact commute_XInv_bEvalRing K f
  | q => exact commute_Q_bEvalRing K f
  | ev g => exact commute_bEvalRing (WeylLoc K) (X_mul_Q K) g f
  | neg _ ih => exact ih.neg_left
  | add _ _ ih1 ih2 => exact ih1.add_left ih2
  | sub _ _ ih1 ih2 => exact ih1.sub_left ih2
  | mul _ _ ih1 ih2 => exact ih1.mul_left ih2
  | pow k _ ih => exact ih.pow_left k

theorem comm {a b : WeylLoc K} (ha : InXQ K a) (hb : InXQ K b) : Commute a b := by
  induction ha with
  | zero => exact Commute.zero_left _
  | one => exact Commute.one_left _
  | algMap r => exact Algebra.commutes r b
  | intCast z => exact Int.cast_commute z b
  | natCast n => exact Nat.cast_commute n b
  | x => exact hb.comm_X.symm
  | xInv => exact hb.comm_XInv.symm
  | q => exact hb.comm_Q.symm
  | ev f => exact (hb.comm_ev f).symm
  | neg _ ih => exact ih.neg_left
  | add _ _ ih1 ih2 => exact ih1.add_left ih2
  | sub _ _ ih1 ih2 => exact ih1.sub_left ih2
  | mul _ _ ih1 ih2 => exact ih1.mul_left ih2
  | pow k _ ih => exact ih.pow_left k

end InXQ

noncomputable def xqSubring (K : Type*) [Field K] : Subring (WeylLoc K) where
  carrier := {a | InXQ K a}
  mul_mem' := InXQ.mul
  one_mem' := InXQ.one
  add_mem' := InXQ.add
  zero_mem' := InXQ.zero
  neg_mem' := InXQ.neg

noncomputable instance instCommRingXQSubring (K : Type*) [Field K] :
    CommRing (xqSubring K) :=
  { (xqSubring K).toRing with
    mul_comm := fun a b => Subtype.ext (a.2.comm b.2).eq }

theorem InXQ.two {K : Type*} [Field K] : InXQ K 2 := by
  rw [← one_add_one_eq_two]
  exact InXQ.one.add InXQ.one

private theorem comm_two_loc {K : Type*} [Field K] (y : WeylLoc K) :
    (2 : WeylLoc K) * y = y * 2 := by
  rw [← one_add_one_eq_two, add_mul, mul_add, one_mul, mul_one]

/-! ### Construction of `mkTau : WeylLoc K →ₐ[K] WeylLoc K` -/

noncomputable def tauU (K : Type*) [Field K] (D_tau : Int) : WeylLoc K :=
  algebraMap K (WeylLoc K) (D_tau : K)

noncomputable def tauUInv (K : Type*) [Field K] (D_tau : Int) : WeylLoc K :=
  algebraMap K (WeylLoc K) ((D_tau : K)⁻¹)

theorem tauU_eq_intCast (K : Type*) [Field K] (D_tau : Int) :
    tauU K D_tau = (D_tau : WeylLoc K) :=
  map_intCast (algebraMap K (WeylLoc K)) D_tau

theorem tauU_mul_tauUInv (K : Type*) [Field K] [CharZero K] {D_tau : Int} (hd : D_tau ≠ 0) :
    tauU K D_tau * tauUInv K D_tau = 1 := by
  rw [tauU, tauUInv, ← map_mul, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hd), map_one]

theorem tauUInv_mul_tauU (K : Type*) [Field K] [CharZero K] {D_tau : Int} (hd : D_tau ≠ 0) :
    tauUInv K D_tau * tauU K D_tau = 1 := by
  rw [tauU, tauUInv, ← map_mul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hd), map_one]

noncomputable def tauImgX (K : Type*) [Field K] : WeylLoc K := - X K
noncomputable def tauImgXInv (K : Type*) [Field K] : WeylLoc K := - XInv K
noncomputable def tauImgQ (K : Type*) [Field K] : WeylLoc K := Q K + 2 * XInv K

noncomputable def tauImgP (K : Type*) [Field K] (D_tau : Int) (tAp : BPoly) : WeylLoc K :=
  - P K - 2 * (XInv K) ^ 2 * Z K +
    tauUInv K D_tau * (XInv K) ^ 8 * bEvalRing (WeylLoc K) (X K) (Q K) tAp

noncomputable def tauImgZ (K : Type*) [Field K] (D_tau : Int) (tAz : BPoly) : WeylLoc K :=
  Z K + tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) tAz

private theorem P_mul_uInv_XInv_pow_ev (K : Type*) [Field K]
    (D_tau : Int) (k : Nat) (f : BPoly) :
    P K * (tauUInv K D_tau * (XInv K) ^ k * bEvalRing (WeylLoc K) (X K) (Q K) f) =
      (tauUInv K D_tau * (XInv K) ^ k * bEvalRing (WeylLoc K) (X K) (Q K) f) * P K +
      tauUInv K D_tau * (XInv K) ^ k * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivX f) -
      (k : WeylLoc K) * tauUInv K D_tau * (XInv K) ^ (k + 1) *
        bEvalRing (WeylLoc K) (X K) (Q K) f := by
  have hc : P K * tauUInv K D_tau = tauUInv K D_tau * P K :=
    (Algebra.commutes ((D_tau : K)⁻¹) (P K)).symm
  have hp := P_mul_bEvalRing (weylQuad K) f
  dsimp only [weylQuad] at hp
  calc P K * (tauUInv K D_tau * (XInv K) ^ k * bEvalRing (WeylLoc K) (X K) (Q K) f)
      = (P K * tauUInv K D_tau) * (XInv K) ^ k * bEvalRing (WeylLoc K) (X K) (Q K) f := by
          simp only [mul_assoc]
    _ = tauUInv K D_tau * (P K * (XInv K) ^ k) * bEvalRing (WeylLoc K) (X K) (Q K) f := by
          rw [hc]; simp only [mul_assoc]
    _ = tauUInv K D_tau * ((XInv K) ^ k * P K - (k : WeylLoc K) * (XInv K) ^ (k + 1)) *
          bEvalRing (WeylLoc K) (X K) (Q K) f := by rw [P_mul_XInv_pow K k]
    _ = tauUInv K D_tau * (XInv K) ^ k * (P K * bEvalRing (WeylLoc K) (X K) (Q K) f) -
          (tauUInv K D_tau * (k : WeylLoc K)) * (XInv K) ^ (k + 1) *
            bEvalRing (WeylLoc K) (X K) (Q K) f := by
          simp only [mul_sub, sub_mul, mul_assoc]
    _ = (tauUInv K D_tau * (XInv K) ^ k * bEvalRing (WeylLoc K) (X K) (Q K) f) * P K +
          tauUInv K D_tau * (XInv K) ^ k * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivX f) -
          (k : WeylLoc K) * tauUInv K D_tau * (XInv K) ^ (k + 1) *
            bEvalRing (WeylLoc K) (X K) (Q K) f := by
          rw [hp, (Nat.cast_commute k (tauUInv K D_tau)).symm.eq]
          simp only [mul_add, mul_assoc]

private theorem Z_mul_uInv_XInv_pow_ev (K : Type*) [Field K]
    (D_tau : Int) (k : Nat) (f : BPoly) :
    Z K * (tauUInv K D_tau * (XInv K) ^ k * bEvalRing (WeylLoc K) (X K) (Q K) f) =
      (tauUInv K D_tau * (XInv K) ^ k * bEvalRing (WeylLoc K) (X K) (Q K) f) * Z K +
      tauUInv K D_tau * (XInv K) ^ k * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivQ f) := by
  have hc : Z K * tauUInv K D_tau = tauUInv K D_tau * Z K :=
    (Algebra.commutes ((D_tau : K)⁻¹) (Z K)).symm
  have hzxk : Z K * (XInv K) ^ k = (XInv K) ^ k * Z K :=
    ((Commute.pow_left (XInv_mul_Z K) k).symm).eq
  have hz := Z_mul_bEvalRing (weylQuad K) f
  dsimp only [weylQuad] at hz
  calc Z K * (tauUInv K D_tau * (XInv K) ^ k * bEvalRing (WeylLoc K) (X K) (Q K) f)
      = (Z K * tauUInv K D_tau) * (XInv K) ^ k * bEvalRing (WeylLoc K) (X K) (Q K) f := by
          simp only [mul_assoc]
    _ = tauUInv K D_tau * (Z K * (XInv K) ^ k) * bEvalRing (WeylLoc K) (X K) (Q K) f := by
          rw [hc]; simp only [mul_assoc]
    _ = tauUInv K D_tau * (XInv K) ^ k * (Z K * bEvalRing (WeylLoc K) (X K) (Q K) f) := by
          rw [hzxk]; simp only [mul_assoc]
    _ = (tauUInv K D_tau * (XInv K) ^ k * bEvalRing (WeylLoc K) (X K) (Q K) f) * Z K +
          tauUInv K D_tau * (XInv K) ^ k * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivQ f) := by
          rw [hz]
          simp only [mul_add, mul_assoc]

private theorem clear_ux_relations {R : Type*} [CommRing R] {u uInv x xInv : R}
    (hu : u * uInv = 1) (hx : x * xInv = 1) :
    (u * x ^ 8) * (uInv * xInv ^ 6) = x ^ 2 ∧
    (u * x ^ 8) * (uInv * xInv ^ 7) = x ∧
    (u * x ^ 8) * (uInv * xInv ^ 8) = 1 ∧
    (u ^ 2 * x ^ 16) * xInv ^ 2 = u ^ 2 * x ^ 14 ∧
    (u ^ 2 * x ^ 16) * xInv ^ 3 = u ^ 2 * x ^ 13 ∧
    (u ^ 2 * x ^ 16) * xInv ^ 4 = u ^ 2 * x ^ 12 ∧
    (u ^ 2 * x ^ 16) * (uInv * xInv ^ 6) = u * x ^ 10 ∧
    (u ^ 2 * x ^ 16) * (uInv * xInv ^ 7) = u * x ^ 9 ∧
    (u ^ 2 * x ^ 16) * (uInv * xInv ^ 8) = u * x ^ 8 ∧
    (u ^ 2 * x ^ 16) * (uInv * xInv ^ 9) = u * x ^ 7 ∧
    (u ^ 2 * x ^ 16) * (uInv * xInv ^ 10) = u * x ^ 6 ∧
    (u ^ 2 * x ^ 16) * (uInv ^ 2 * xInv ^ 12) = x ^ 4 ∧
    (u ^ 2 * x ^ 16) * (uInv ^ 2 * xInv ^ 14) = x ^ 2 ∧
    (u ^ 2 * x ^ 16) * (uInv ^ 2 * xInv ^ 16) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (u * x ^ 8) * (uInv * xInv ^ 6) = (u * uInv) * (x * xInv) ^ 6 * x ^ 2 := by ring
      _ = x ^ 2 := by rw [hu, hx]; ring
  · calc (u * x ^ 8) * (uInv * xInv ^ 7) = (u * uInv) * (x * xInv) ^ 7 * x := by ring
      _ = x := by rw [hu, hx]; ring
  · calc (u * x ^ 8) * (uInv * xInv ^ 8) = (u * uInv) * (x * xInv) ^ 8 := by ring
      _ = 1 := by rw [hu, hx]; ring
  · calc (u ^ 2 * x ^ 16) * xInv ^ 2 = (x * xInv) ^ 2 * (u ^ 2 * x ^ 14) := by ring
      _ = u ^ 2 * x ^ 14 := by rw [hx]; ring
  · calc (u ^ 2 * x ^ 16) * xInv ^ 3 = (x * xInv) ^ 3 * (u ^ 2 * x ^ 13) := by ring
      _ = u ^ 2 * x ^ 13 := by rw [hx]; ring
  · calc (u ^ 2 * x ^ 16) * xInv ^ 4 = (x * xInv) ^ 4 * (u ^ 2 * x ^ 12) := by ring
      _ = u ^ 2 * x ^ 12 := by rw [hx]; ring
  · calc (u ^ 2 * x ^ 16) * (uInv * xInv ^ 6) = (u * uInv) * (x * xInv) ^ 6 * (u * x ^ 10) := by ring
      _ = u * x ^ 10 := by rw [hu, hx]; ring
  · calc (u ^ 2 * x ^ 16) * (uInv * xInv ^ 7) = (u * uInv) * (x * xInv) ^ 7 * (u * x ^ 9) := by ring
      _ = u * x ^ 9 := by rw [hu, hx]; ring
  · calc (u ^ 2 * x ^ 16) * (uInv * xInv ^ 8) = (u * uInv) * (x * xInv) ^ 8 * (u * x ^ 8) := by ring
      _ = u * x ^ 8 := by rw [hu, hx]; ring
  · calc (u ^ 2 * x ^ 16) * (uInv * xInv ^ 9) = (u * uInv) * (x * xInv) ^ 9 * (u * x ^ 7) := by ring
      _ = u * x ^ 7 := by rw [hu, hx]; ring
  · calc (u ^ 2 * x ^ 16) * (uInv * xInv ^ 10) = (u * uInv) * (x * xInv) ^ 10 * (u * x ^ 6) := by ring
      _ = u * x ^ 6 := by rw [hu, hx]; ring
  · calc (u ^ 2 * x ^ 16) * (uInv ^ 2 * xInv ^ 12) = (u * uInv) ^ 2 * (x * xInv) ^ 12 * x ^ 4 := by ring
      _ = x ^ 4 := by rw [hu, hx]; ring
  · calc (u ^ 2 * x ^ 16) * (uInv ^ 2 * xInv ^ 14) = (u * uInv) ^ 2 * (x * xInv) ^ 14 * x ^ 2 := by ring
      _ = x ^ 2 := by rw [hu, hx]; ring
  · calc (u ^ 2 * x ^ 16) * (uInv ^ 2 * xInv ^ 16) = (u * uInv) ^ 2 * (x * xInv) ^ 16 := by ring
      _ = 1 := by rw [hu, hx]; ring

theorem tauWeylPoly_eq_zero_of_kron (K : Type*) [Field K]
    {D_tau : Int} {tAp tAz : BPoly}
    (hTauBd : checkTauDataBounded D_tau tAp tAz = true)
    (hTauWeyl :
      ((mkVxPows kronBx).x2 * (evalJet2 tAz kronBx kronBq).dx -
       6 * kronBx * (evalJet2 tAz kronBx kronBq).v +
       2 * (evalJet2 tAz kronBx kronBq).dq +
       (evalJet2 tAp kronBx kronBq).dq == 0) = true) :
    bEvalRing (WeylLoc K) (X K) (Q K) (tauWeylPoly tAp tAz) = 0 := by
  have hd := tauDataBounded_of_bool hTauBd
  apply bEvalRing_eq_zero_of_kron (WeylLoc K) (X K) (Q K) kronM_pos
  · apply bDegQLe_mono (by decide : 6 ≤ kronDq)
    exact bDegQLe_bAdd
      (bDegQLe_bSub (bDegQLe_bShiftX 2 hd.az_ddx) (bDegQLe_bScale 6 (bDegQLe_bShiftX 1 hd.az_dv)))
      (bDegQLe_bAdd (bDegQLe_bScale 2 hd.az_ddq) hd.ap_ddq)
  · dsimp only [tauWeylPoly]
    have h1 := bL1_bAdd
      (bSub (bShiftX 2 (bDerivX tAz)) (bScale 6 (bShiftX 1 tAz)))
      (bAdd (bScale 2 (bDerivQ tAz)) (bDerivQ tAp))
    have h2 := bL1_bSub (bShiftX 2 (bDerivX tAz)) (bScale 6 (bShiftX 1 tAz))
    have h3 := bL1_bAdd (bScale 2 (bDerivQ tAz)) (bDerivQ tAp)
    rw [bL1_bShiftX, bL1_bScale, bL1_bShiftX] at h2
    rw [bL1_bScale] at h3
    change _ ≤ bL1 (bDerivX tAz) + 6 * bL1 tAz at h2
    change _ ≤ 2 * bL1 (bDerivQ tAz) + bL1 (bDerivQ tAp) at h3
    have hlt : 10 * tauBoundSmall < kronM := by decide
    have := hd.az_ldx; have := hd.az_lv; have := hd.az_ldq; have := hd.ap_ldq
    omega
  · change bEval (tauWeylPoly tAp tAz) kronBx kronBq = 0
    dsimp only [tauWeylPoly]
    rw [← bEvalRing_int, bEvalRing_bAdd, bEvalRing_bSub, bEvalRing_bAdd,
      bEvalRing_bShiftX, bEvalRing_bScale, bEvalRing_bShiftX, bEvalRing_bScale,
      bEvalRing_int, bEvalRing_int, bEvalRing_int, bEvalRing_int]
    have hx2 : (mkVxPows kronBx).x2 = kronBx ^ 2 := (mkVxPows_spec kronBx).2.1
    have heq := beq_iff_eq.mp hTauWeyl
    dsimp only [evalJet2, mkPolyJet2] at heq
    rw [hx2] at heq
    rw [← heq]
    push_cast
    ring

theorem tauImg_relations (K : Type*) [Field K] [CharZero K]
    {D_tau : Int} {tAp tAz : BPoly}
    (hTauBd : checkTauDataBounded D_tau tAp tAz = true)
    (hTauWeyl :
      ((mkVxPows kronBx).x2 * (evalJet2 tAz kronBx kronBq).dx -
       6 * kronBx * (evalJet2 tAz kronBx kronBq).v +
       2 * (evalJet2 tAz kronBx kronBq).dq +
       (evalJet2 tAp kronBx kronBq).dq == 0) = true) :
    (tauImgX K * tauImgXInv K = 1) ∧
    (tauImgXInv K * tauImgX K = 1) ∧
    (tauImgX K * tauImgQ K = tauImgQ K * tauImgX K) ∧
    (tauImgP K D_tau tAp * tauImgZ K D_tau tAz = tauImgZ K D_tau tAz * tauImgP K D_tau tAp) ∧
    (tauImgP K D_tau tAp * tauImgQ K = tauImgQ K * tauImgP K D_tau tAp) ∧
    (tauImgZ K D_tau tAz * tauImgX K = tauImgX K * tauImgZ K D_tau tAz) ∧
    (tauImgP K D_tau tAp * tauImgX K = tauImgX K * tauImgP K D_tau tAp + 1) ∧
    (tauImgZ K D_tau tAz * tauImgQ K = tauImgQ K * tauImgZ K D_tau tAz + 1) := by
  have hd := tauDataBounded_of_bool hTauBd
  have hE_in : InXQ K (tauUInv K D_tau * (XInv K) ^ 8 * bEvalRing (WeylLoc K) (X K) (Q K) tAp) :=
    ((InXQ.algMap _).mul (InXQ.xInv.pow 8)).mul (InXQ.ev tAp)
  have hF_in : InXQ K (tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) tAz) :=
    ((InXQ.algMap _).mul (InXQ.xInv.pow 6)).mul (InXQ.ev tAz)
  have hQ_in : InXQ K (tauImgQ K) := InXQ.q.add (InXQ.two.mul InXQ.xInv)
  have hX_in : InXQ K (tauImgX K) := InXQ.x.neg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [tauImgX, tauImgXInv]; rw [neg_mul_neg, X_mul_XInv]
  · dsimp [tauImgX, tauImgXInv]; rw [neg_mul_neg, XInv_mul_X]
  · exact (hX_in.comm hQ_in).eq
  · -- `[tauImgP, tauImgZ] = 0` via `tauWeylPoly_eq_zero_of_kron`
    have hweyl := tauWeylPoly_eq_zero_of_kron K hTauBd hTauWeyl
    let E := tauUInv K D_tau * (XInv K) ^ 8 * bEvalRing (WeylLoc K) (X K) (Q K) tAp
    let F := tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) tAz
    have hEF : E * F = F * E := (hE_in.comm hF_in).eq
    have hPF : P K * F = F * P K +
        tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivX tAz) -
        (6 : Nat) * tauUInv K D_tau * (XInv K) ^ (6 + 1) *
          bEvalRing (WeylLoc K) (X K) (Q K) tAz :=
      P_mul_uInv_XInv_pow_ev K D_tau 6 tAz
    have hZF : Z K * F = F * Z K +
        tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivQ tAz) :=
      Z_mul_uInv_XInv_pow_ev K D_tau 6 tAz
    have hZE : Z K * E = E * Z K +
        tauUInv K D_tau * (XInv K) ^ 8 * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivQ tAp) :=
      Z_mul_uInv_XInv_pow_ev K D_tau 8 tAp
    have hZX2 : Z K * (XInv K) ^ 2 = (XInv K) ^ 2 * Z K :=
      ((Commute.pow_left (XInv_mul_Z K) 2).symm).eq
    have hZ2X2 : Z K * (2 * (XInv K) ^ 2 * Z K) = (2 * (XInv K) ^ 2 * Z K) * Z K := by
      calc Z K * (2 * (XInv K) ^ 2 * Z K)
          = (Z K * 2) * (XInv K) ^ 2 * Z K := by simp only [mul_assoc]
        _ = 2 * (Z K * (XInv K) ^ 2) * Z K := by
            rw [← comm_two_loc (Z K)]; simp only [mul_assoc]
        _ = (2 * (XInv K) ^ 2 * Z K) * Z K := by rw [hZX2]; simp only [mul_assoc]
    have hF2X2 : F * (2 * (XInv K) ^ 2 * Z K) = 2 * (XInv K) ^ 2 * (F * Z K) := by
      have hc : F * (2 * (XInv K) ^ 2) = (2 * (XInv K) ^ 2) * F :=
        (hF_in.comm (InXQ.two.mul (InXQ.xInv.pow 2))).eq
      calc F * (2 * (XInv K) ^ 2 * Z K)
          = (F * (2 * (XInv K) ^ 2)) * Z K := (mul_assoc _ _ _).symm
        _ = 2 * (XInv K) ^ 2 * (F * Z K) := by rw [hc, mul_assoc]
    have hdiff : tauImgP K D_tau tAp * tauImgZ K D_tau tAz -
        tauImgZ K D_tau tAz * tauImgP K D_tau tAp =
        -(tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivX tAz)) +
        (6 : Nat) * tauUInv K D_tau * (XInv K) ^ (6 + 1) *
          bEvalRing (WeylLoc K) (X K) (Q K) tAz -
        2 * (XInv K) ^ 2 *
          (tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivQ tAz)) -
        tauUInv K D_tau * (XInv K) ^ 8 * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivQ tAp) := by
      change (-P K - 2 * (XInv K) ^ 2 * Z K + E) * (Z K + F) -
             (Z K + F) * (-P K - 2 * (XInv K) ^ 2 * Z K + E) = _
      simp only [mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg]
      rw [← P_mul_Z K, hZ2X2, hEF, hPF, hZE, hF2X2]
      rw [mul_assoc (2 * (XInv K) ^ 2) (Z K) F, hZF, mul_add (2 * (XInv K) ^ 2)]
      abel
    have hcleared : (tauU K D_tau * (X K) ^ 8) *
        (tauImgP K D_tau tAp * tauImgZ K D_tau tAz -
          tauImgZ K D_tau tAz * tauImgP K D_tau tAp) =
        - bEvalRing (WeylLoc K) (X K) (Q K) (tauWeylPoly tAp tAz) := by
      rw [hdiff]
      let xu : xqSubring K := ⟨tauU K D_tau, InXQ.algMap _⟩
      let xuInv : xqSubring K := ⟨tauUInv K D_tau, InXQ.algMap _⟩
      let xx : xqSubring K := ⟨X K, InXQ.x⟩
      let xxInv : xqSubring K := ⟨XInv K, InXQ.xInv⟩
      let eAz : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) tAz, InXQ.ev _⟩
      let eAzX : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) (bDerivX tAz), InXQ.ev _⟩
      let eAzQ : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) (bDerivQ tAz), InXQ.ev _⟩
      let eApQ : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) (bDerivQ tAp), InXQ.ev _⟩
      have hu_eq : xu * xuInv = 1 := Subtype.ext (by simp [xu, xuInv, tauU_mul_tauUInv K hd.d_ne])
      have hx_eq : xx * xxInv = 1 := Subtype.ext (by simp [xx, xxInv, X_mul_XInv K])
      rcases clear_ux_relations hu_eq hx_eq with ⟨c1, c2, c3, _⟩
      have hsub : (xu * xx ^ 8) *
          (-(xuInv * xxInv ^ 6 * eAzX) + (6 : xqSubring K) * xuInv * xxInv ^ 7 * eAz -
            2 * xxInv ^ 2 * (xuInv * xxInv ^ 6 * eAzQ) - xuInv * xxInv ^ 8 * eApQ) =
          -(xx ^ 2 * eAzX - (6 : Int) * (xx * eAz) + (2 : Int) * eAzQ + eApQ) := by
        calc (xu * xx ^ 8) *
            (-(xuInv * xxInv ^ 6 * eAzX) + (6 : xqSubring K) * xuInv * xxInv ^ 7 * eAz -
              2 * xxInv ^ 2 * (xuInv * xxInv ^ 6 * eAzQ) - xuInv * xxInv ^ 8 * eApQ)
            = -(((xu * xx ^ 8) * (xuInv * xxInv ^ 6)) * eAzX) +
              (6 : xqSubring K) * (((xu * xx ^ 8) * (xuInv * xxInv ^ 7)) * eAz) -
              2 * (((xu * xx ^ 8) * (xuInv * xxInv ^ 8)) * eAzQ) -
              ((xu * xx ^ 8) * (xuInv * xxInv ^ 8)) * eApQ := by ring
          _ = -(xx ^ 2 * eAzX - (6 : Int) * (xx * eAz) + (2 : Int) * eAzQ + eApQ) := by
              rw [c1, c2, c3]; ring
      have hval := congrArg (xqSubring K).subtype hsub
      simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, map_intCast,
        Subring.subtype_apply, xu, xuInv, xx, xxInv, eAz, eAzX, eAzQ, eApQ] at hval
      dsimp only [tauWeylPoly]
      rw [bEvalRing_bAdd, bEvalRing_bSub, bEvalRing_bAdd, bEvalRing_bShiftX,
        bEvalRing_bScale, bEvalRing_bShiftX, bEvalRing_bScale, pow_one]
      simp only [Int.cast_ofNat, Nat.cast_ofNat] at hval ⊢
      rw [hval]
      abel
    rw [hweyl, neg_zero] at hcleared
    have hcancel : tauImgP K D_tau tAp * tauImgZ K D_tau tAz -
        tauImgZ K D_tau tAz * tauImgP K D_tau tAp = 0 := by
      have hleft : ((XInv K) ^ 8 * tauUInv K D_tau) * (tauU K D_tau * (X K) ^ 8) = 1 := by
        calc ((XInv K) ^ 8 * tauUInv K D_tau) * (tauU K D_tau * (X K) ^ 8)
            = (XInv K) ^ 8 * (tauUInv K D_tau * tauU K D_tau) * (X K) ^ 8 := by
                simp only [mul_assoc]
          _ = 1 := by rw [tauUInv_mul_tauU K hd.d_ne, mul_one, XInv_pow_mul_X_pow K 8]
      calc tauImgP K D_tau tAp * tauImgZ K D_tau tAz -
              tauImgZ K D_tau tAz * tauImgP K D_tau tAp
          = (((XInv K) ^ 8 * tauUInv K D_tau) * (tauU K D_tau * (X K) ^ 8)) *
              (tauImgP K D_tau tAp * tauImgZ K D_tau tAz -
                tauImgZ K D_tau tAz * tauImgP K D_tau tAp) := by rw [hleft, one_mul]
        _ = ((XInv K) ^ 8 * tauUInv K D_tau) *
              ((tauU K D_tau * (X K) ^ 8) *
                (tauImgP K D_tau tAp * tauImgZ K D_tau tAz -
                  tauImgZ K D_tau tAz * tauImgP K D_tau tAp)) := by rw [mul_assoc]
        _ = 0 := by rw [hcleared, mul_zero]
    exact sub_eq_zero.mp hcancel
  · -- `tauImgP * tauImgQ = tauImgQ * tauImgP`
    let E := tauUInv K D_tau * (XInv K) ^ 8 * bEvalRing (WeylLoc K) (X K) (Q K) tAp
    change (-P K - 2 * (XInv K) ^ 2 * Z K + E) * (Q K + 2 * XInv K) =
           (Q K + 2 * XInv K) * (-P K - 2 * (XInv K) ^ 2 * Z K + E)
    have hEQ1 : E * Q K = Q K * E := (hE_in.comm InXQ.q).eq
    have hEQ2 : E * (2 * XInv K) = (2 * XInv K) * E := (hE_in.comm (InXQ.two.mul InXQ.xInv)).eq
    have hP2 : P K * (2 * XInv K) = (2 * XInv K) * P K - 2 * (XInv K) ^ 2 := by
      calc P K * (2 * XInv K) = (P K * 2) * XInv K := (mul_assoc _ _ _).symm
        _ = 2 * (P K * XInv K) := by rw [← comm_two_loc (P K), mul_assoc]
        _ = (2 * XInv K) * P K - 2 * (XInv K) ^ 2 := by
            rw [P_mul_XInv K, mul_sub, sq]; simp only [mul_assoc]
    have h2X2_Q : (2 * (XInv K) ^ 2) * Q K = Q K * (2 * (XInv K) ^ 2) :=
      ((InXQ.two.mul (InXQ.xInv.pow 2)).comm InXQ.q).eq
    have hZ_Q : (2 * (XInv K) ^ 2 * Z K) * Q K = Q K * (2 * (XInv K) ^ 2 * Z K) + 2 * (XInv K) ^ 2 := by
      calc (2 * (XInv K) ^ 2 * Z K) * Q K
          = 2 * (XInv K) ^ 2 * (Z K * Q K) := mul_assoc _ _ _
        _ = ((2 * (XInv K) ^ 2) * Q K) * Z K + 2 * (XInv K) ^ 2 := by
            rw [Z_mul_Q K, mul_add, mul_one]; simp only [mul_assoc]
        _ = Q K * (2 * (XInv K) ^ 2 * Z K) + 2 * (XInv K) ^ 2 := by rw [h2X2_Q, mul_assoc]
    have hZ_2X : (2 * (XInv K) ^ 2 * Z K) * (2 * XInv K) =
        (2 * XInv K) * (2 * (XInv K) ^ 2 * Z K) := by
      have h1 : Z K * (2 * XInv K) = (2 * XInv K) * Z K := by
        calc Z K * (2 * XInv K) = (Z K * 2) * XInv K := (mul_assoc _ _ _).symm
          _ = 2 * (Z K * XInv K) := by rw [← comm_two_loc (Z K), mul_assoc]
          _ = (2 * XInv K) * Z K := by rw [← XInv_mul_Z K, mul_assoc]
      have h2 : (2 * (XInv K) ^ 2) * (2 * XInv K) = (2 * XInv K) * (2 * (XInv K) ^ 2) :=
        ((InXQ.two.mul (InXQ.xInv.pow 2)).comm (InXQ.two.mul InXQ.xInv)).eq
      calc (2 * (XInv K) ^ 2 * Z K) * (2 * XInv K)
          = (2 * (XInv K) ^ 2) * (Z K * (2 * XInv K)) := mul_assoc _ _ _
        _ = ((2 * (XInv K) ^ 2) * (2 * XInv K)) * Z K := by rw [h1, ← mul_assoc]
        _ = (2 * XInv K) * (2 * (XInv K) ^ 2 * Z K) := by rw [h2, mul_assoc]
    simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg]
    rw [hEQ1, hEQ2, P_mul_Q K, hP2, hZ_Q, hZ_2X]
    abel
  · -- `tauImgZ * tauImgX = tauImgX * tauImgZ`
    dsimp [tauImgZ, tauImgX]
    have hFX : (tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) tAz) * X K =
        X K * (tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) tAz) :=
      hF_in.comm_X.eq
    simp only [add_mul, mul_add, mul_neg, neg_mul, Z_mul_X K, hFX]
    abel
  · -- `tauImgP * tauImgX = tauImgX * tauImgP + 1`
    dsimp [tauImgP, tauImgX]
    have hEX : (tauUInv K D_tau * (XInv K) ^ 8 * bEvalRing (WeylLoc K) (X K) (Q K) tAp) * X K =
        X K * (tauUInv K D_tau * (XInv K) ^ 8 * bEvalRing (WeylLoc K) (X K) (Q K) tAp) :=
      hE_in.comm_X.eq
    have hZX : (2 * (XInv K) ^ 2 * Z K) * X K = X K * (2 * (XInv K) ^ 2 * Z K) := by
      have h1 : (2 * (XInv K) ^ 2) * X K = X K * (2 * (XInv K) ^ 2) :=
        ((InXQ.two.mul (InXQ.xInv.pow 2)).comm_X).eq
      calc (2 * (XInv K) ^ 2 * Z K) * X K = (2 * (XInv K) ^ 2) * (Z K * X K) := mul_assoc _ _ _
        _ = ((2 * (XInv K) ^ 2) * X K) * Z K := by rw [Z_mul_X K, ← mul_assoc]
        _ = X K * (2 * (XInv K) ^ 2 * Z K) := by rw [h1, mul_assoc]
    simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg]
    rw [P_mul_X K, hEX, hZX]
    abel
  · -- `tauImgZ * tauImgQ = tauImgQ * tauImgZ + 1`
    dsimp [tauImgZ, tauImgQ]
    have hFQ : (tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) tAz) *
        (Q K + 2 * XInv K) =
        (Q K + 2 * XInv K) *
        (tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) tAz) :=
      (hF_in.comm hQ_in).eq
    have hZ2X : Z K * (2 * XInv K) = (2 * XInv K) * Z K := by
      calc Z K * (2 * XInv K) = (Z K * 2) * XInv K := (mul_assoc _ _ _).symm
        _ = 2 * (Z K * XInv K) := by rw [← comm_two_loc (Z K), mul_assoc]
        _ = (2 * XInv K) * Z K := by rw [← XInv_mul_Z K, mul_assoc]
    rw [add_mul, mul_add (Q K + 2 * XInv K), hFQ, mul_add (Z K), add_mul (Q K) (2 * XInv K) (Z K),
      Z_mul_Q K, hZ2X]
    abel

/-- The lifted localized endomorphism `τ̃ : WeylLoc K →ₐ[K] WeylLoc K`. -/
noncomputable def mkTau (K : Type*) [Field K] [CharZero K]
    (D_tau : Int) (tAp tAz : BPoly)
    (hTauBd : checkTauDataBounded D_tau tAp tAz = true)
    (hTauWeyl :
      ((mkVxPows kronBx).x2 * (evalJet2 tAz kronBx kronBq).dx -
       6 * kronBx * (evalJet2 tAz kronBx kronBq).v +
       2 * (evalJet2 tAz kronBx kronBq).dq +
       (evalJet2 tAp kronBx kronBq).dq == 0) = true) :
    WeylLoc K →ₐ[K] WeylLoc K :=
  let h := tauImg_relations K hTauBd hTauWeyl
  lift K (tauImgX K) (tauImgXInv K) (tauImgQ K) (tauImgP K D_tau tAp) (tauImgZ K D_tau tAz)
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

@[simp]
theorem mkTau_X (K : Type*) [Field K] [CharZero K]
    (D_tau : Int) (tAp tAz : BPoly)
    (hTauBd : checkTauDataBounded D_tau tAp tAz = true)
    (hTauWeyl :
      ((mkVxPows kronBx).x2 * (evalJet2 tAz kronBx kronBq).dx -
       6 * kronBx * (evalJet2 tAz kronBx kronBq).v +
       2 * (evalJet2 tAz kronBx kronBq).dq +
       (evalJet2 tAp kronBx kronBq).dq == 0) = true) :
    mkTau K D_tau tAp tAz hTauBd hTauWeyl (X K) = - X K := by
  unfold mkTau
  exact lift_X K _ _ _ _ _ _ _ _ _ _ _ _ _

@[simp]
theorem mkTau_Q (K : Type*) [Field K] [CharZero K]
    (D_tau : Int) (tAp tAz : BPoly)
    (hTauBd : checkTauDataBounded D_tau tAp tAz = true)
    (hTauWeyl :
      ((mkVxPows kronBx).x2 * (evalJet2 tAz kronBx kronBq).dx -
       6 * kronBx * (evalJet2 tAz kronBx kronBq).v +
       2 * (evalJet2 tAz kronBx kronBq).dq +
       (evalJet2 tAp kronBx kronBq).dq == 0) = true) :
    mkTau K D_tau tAp tAz hTauBd hTauWeyl (Q K) = Q K + 2 * XInv K := by
  unfold mkTau
  exact lift_Q K _ _ _ _ _ _ _ _ _ _ _ _ _

@[simp]
theorem mkTau_P (K : Type*) [Field K] [CharZero K]
    (D_tau : Int) (tAp tAz : BPoly)
    (hTauBd : checkTauDataBounded D_tau tAp tAz = true)
    (hTauWeyl :
      ((mkVxPows kronBx).x2 * (evalJet2 tAz kronBx kronBq).dx -
       6 * kronBx * (evalJet2 tAz kronBx kronBq).v +
       2 * (evalJet2 tAz kronBx kronBq).dq +
       (evalJet2 tAp kronBx kronBq).dq == 0) = true) :
    mkTau K D_tau tAp tAz hTauBd hTauWeyl (P K) = tauImgP K D_tau tAp := by
  unfold mkTau
  exact lift_P K _ _ _ _ _ _ _ _ _ _ _ _ _

@[simp]
theorem mkTau_Z (K : Type*) [Field K] [CharZero K]
    (D_tau : Int) (tAp tAz : BPoly)
    (hTauBd : checkTauDataBounded D_tau tAp tAz = true)
    (hTauWeyl :
      ((mkVxPows kronBx).x2 * (evalJet2 tAz kronBx kronBq).dx -
       6 * kronBx * (evalJet2 tAz kronBx kronBq).v +
       2 * (evalJet2 tAz kronBx kronBq).dq +
       (evalJet2 tAp kronBx kronBq).dq == 0) = true) :
    mkTau K D_tau tAp tAz hTauBd hTauWeyl (Z K) = tauImgZ K D_tau tAz := by
  unfold mkTau
  exact lift_Z K _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ### 6-Slot Projective Invariance Certificate (`mkTau_fixes_evalQuadOp_of_kron`) -/

def tauProjBound : Int := intPowNat 3 22 * kronBoundJet
def tauGammaBound : Int := 12 * (tauBoundSmall * tauBoundSmall)

private theorem tau_small_mul_le {a b k m : Int}
    (_ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ k * tauBoundSmall) (hb : b ≤ m * tauBoundSmall)
    (hk0 : 0 ≤ k) :
    a * b ≤ (k * m) * (tauBoundSmall * tauBoundSmall) := by
  have hS0 : 0 ≤ tauBoundSmall := intPowNat_nonneg (intPowNat_nonneg (by decide) 45) 4
  have h1 : a * b ≤ (k * tauBoundSmall) * (m * tauBoundSmall) :=
    Int.mul_le_mul ha hb hb0 (Int.mul_nonneg hk0 hS0)
  have h2 : (k * tauBoundSmall) * (m * tauBoundSmall) =
      (k * m) * (tauBoundSmall * tauBoundSmall) := by ring
  omega

private theorem gamma_bounds {D_tau : Int} {tAp tAz : BPoly}
    (hd : TauDataBounded D_tau tAp tAz) :
    (bDegQLe 13 (mkGamma20 D_tau tAp) ∧ bL1 (mkGamma20 D_tau tAp) ≤ tauGammaBound) ∧
    (bDegQLe 13 (mkGamma11 D_tau tAp tAz) ∧ bL1 (mkGamma11 D_tau tAp tAz) ≤ tauGammaBound) ∧
    (bDegQLe 13 (mkGamma02 D_tau tAz) ∧ bL1 (mkGamma02 D_tau tAz) ≤ tauGammaBound) := by
  have hd_abs0 : 0 ≤ (D_tau.natAbs : Int) := Int.natCast_nonneg _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp [mkGamma20]
    apply bDegQLe_bAdd
    · apply bDegQLe_mono (by decide : 6 ≤ 13)
      exact bDegQLe_bSub
        (bDegQLe_bScale (-D_tau)
          (bDegQLe_bSub (bDegQLe_bShiftX 8 hd.ap_ddx)
            (bDegQLe_bScale 8 (bDegQLe_bShiftX 7 hd.ap_dv))))
        (bDegQLe_bScale (2 * D_tau) (bDegQLe_bShiftX 6 hd.ap_ddq))
    · exact bDegQLe_bMul hd.ap_dv hd.ap_dv
  · dsimp [mkGamma20, tauGammaBound]
    have h1 := bL1_bAdd
      (bSub (bScale (-D_tau) (bSub (bShiftX 8 (bDerivX tAp)) (bScale 8 (bShiftX 7 tAp))))
            (bScale (2 * D_tau) (bShiftX 6 (bDerivQ tAp))))
      (bMul tAp tAp)
    have h2 := bL1_bSub
      (bScale (-D_tau) (bSub (bShiftX 8 (bDerivX tAp)) (bScale 8 (bShiftX 7 tAp))))
      (bScale (2 * D_tau) (bShiftX 6 (bDerivQ tAp)))
    rw [bL1_bScale, bL1_bScale, bL1_bShiftX, Int.natAbs_neg, int_natAbs_mul] at h2
    have h2abs : ((2 : Int).natAbs : Int) = 2 := rfl
    rw [h2abs] at h2
    have h3 := bL1_bSub (bShiftX 8 (bDerivX tAp)) (bScale 8 (bShiftX 7 tAp))
    rw [bL1_bShiftX, bL1_bScale, bL1_bShiftX] at h3
    have h8abs : ((8 : Int).natAbs : Int) = 8 := rfl
    rw [h8abs] at h3
    have hm1 := tau_small_mul_le hd_abs0
      (bL1_nonneg (bSub (bShiftX 8 (bDerivX tAp)) (bScale 8 (bShiftX 7 tAp))))
      (by simpa using hd.d_bd : (D_tau.natAbs : Int) ≤ 1 * tauBoundSmall)
      (by have := hd.ap_ldx; have := hd.ap_lv; omega : _ ≤ 9 * tauBoundSmall) (by decide)
    have hm2 := tau_small_mul_le (by omega : 0 ≤ 2 * (D_tau.natAbs : Int))
      (bL1_nonneg (bDerivQ tAp))
      (by have := hd.d_bd; omega : 2 * (D_tau.natAbs : Int) ≤ 2 * tauBoundSmall)
      (by simpa using hd.ap_ldq : bL1 (bDerivQ tAp) ≤ 1 * tauBoundSmall) (by decide)
    have hm3 := Int.le_trans (bL1_bMul tAp tAp)
      (tau_small_mul_le (bL1_nonneg tAp) (bL1_nonneg tAp)
        (by simpa using hd.ap_lv : bL1 tAp ≤ 1 * tauBoundSmall)
        (by simpa using hd.ap_lv : bL1 tAp ≤ 1 * tauBoundSmall) (by decide))
    omega
  · dsimp [mkGamma11]
    apply bDegQLe_bAdd
    · apply bDegQLe_mono (by decide : 6 ≤ 13)
      exact bDegQLe_bSub
        (bDegQLe_bScale (-D_tau)
          (bDegQLe_bSub (bDegQLe_bShiftX 10 hd.az_ddx)
            (bDegQLe_bScale 6 (bDegQLe_bShiftX 9 hd.az_dv))))
        (bDegQLe_bScale (2 * D_tau) (bDegQLe_bShiftX 8 hd.az_ddq))
    · exact bDegQLe_bShiftX 2 (bDegQLe_bMul hd.ap_dv hd.az_dv)
  · dsimp [mkGamma11, tauGammaBound]
    have h1 := bL1_bAdd
      (bSub (bScale (-D_tau) (bSub (bShiftX 10 (bDerivX tAz)) (bScale 6 (bShiftX 9 tAz))))
            (bScale (2 * D_tau) (bShiftX 8 (bDerivQ tAz))))
      (bShiftX 2 (bMul tAp tAz))
    rw [bL1_bShiftX] at h1
    have h2 := bL1_bSub
      (bScale (-D_tau) (bSub (bShiftX 10 (bDerivX tAz)) (bScale 6 (bShiftX 9 tAz))))
      (bScale (2 * D_tau) (bShiftX 8 (bDerivQ tAz)))
    rw [bL1_bScale, bL1_bScale, bL1_bShiftX, Int.natAbs_neg, int_natAbs_mul] at h2
    have h2abs : ((2 : Int).natAbs : Int) = 2 := rfl
    rw [h2abs] at h2
    have h3 := bL1_bSub (bShiftX 10 (bDerivX tAz)) (bScale 6 (bShiftX 9 tAz))
    rw [bL1_bShiftX, bL1_bScale, bL1_bShiftX] at h3
    have h6abs : ((6 : Int).natAbs : Int) = 6 := rfl
    rw [h6abs] at h3
    have hm1 := tau_small_mul_le hd_abs0
      (bL1_nonneg (bSub (bShiftX 10 (bDerivX tAz)) (bScale 6 (bShiftX 9 tAz))))
      (by simpa using hd.d_bd : (D_tau.natAbs : Int) ≤ 1 * tauBoundSmall)
      (by have := hd.az_ldx; have := hd.az_lv; omega : _ ≤ 7 * tauBoundSmall) (by decide)
    have hm2 := tau_small_mul_le (by omega : 0 ≤ 2 * (D_tau.natAbs : Int))
      (bL1_nonneg (bDerivQ tAz))
      (by have := hd.d_bd; omega : 2 * (D_tau.natAbs : Int) ≤ 2 * tauBoundSmall)
      (by simpa using hd.az_ldq : bL1 (bDerivQ tAz) ≤ 1 * tauBoundSmall) (by decide)
    have hm3 := Int.le_trans (bL1_bMul tAp tAz)
      (tau_small_mul_le (bL1_nonneg tAp) (bL1_nonneg tAz)
        (by simpa using hd.ap_lv : bL1 tAp ≤ 1 * tauBoundSmall)
        (by simpa using hd.az_lv : bL1 tAz ≤ 1 * tauBoundSmall) (by decide))
    have hS2 : 0 ≤ tauBoundSmall * tauBoundSmall :=
      Int.mul_nonneg (intPowNat_nonneg (intPowNat_nonneg (by decide) 45) 4)
        (intPowNat_nonneg (intPowNat_nonneg (by decide) 45) 4)
    omega
  · dsimp [mkGamma02]
    apply bDegQLe_bAdd
    · apply bDegQLe_mono (by decide : 6 ≤ 13)
      exact bDegQLe_bScale D_tau (bDegQLe_bShiftX 10 hd.az_ddq)
    · exact bDegQLe_bShiftX 4 (bDegQLe_bMul hd.az_dv hd.az_dv)
  · dsimp [mkGamma02, tauGammaBound]
    have h1 := bL1_bAdd (bScale D_tau (bShiftX 10 (bDerivQ tAz))) (bShiftX 4 (bMul tAz tAz))
    rw [bL1_bScale, bL1_bShiftX, bL1_bShiftX] at h1
    have hm1 := tau_small_mul_le hd_abs0 (bL1_nonneg (bDerivQ tAz))
      (by simpa using hd.d_bd : (D_tau.natAbs : Int) ≤ 1 * tauBoundSmall)
      (by simpa using hd.az_ldq : bL1 (bDerivQ tAz) ≤ 1 * tauBoundSmall) (by decide)
    have hm2 := Int.le_trans (bL1_bMul tAz tAz)
      (tau_small_mul_le (bL1_nonneg tAz) (bL1_nonneg tAz)
        (by simpa using hd.az_lv : bL1 tAz ≤ 1 * tauBoundSmall)
        (by simpa using hd.az_lv : bL1 tAz ≤ 1 * tauBoundSmall) (by decide))
    have hS2 : 0 ≤ tauBoundSmall * tauBoundSmall :=
      Int.mul_nonneg (intPowNat_nonneg (intPowNat_nonneg (by decide) 45) 4)
        (intPowNat_nonneg (intPowNat_nonneg (by decide) 45) 4)
    omega

private theorem tauFixPolys_eq_zero_of_kron (K : Type*) [Field K]
    {D_tau : Int} {tAp tAz : BPoly} {A : QuadOpData}
    (hTauBd : checkTauDataBounded D_tau tAp tAz = true)
    (hABd : checkQuadOpBounded A = true)
    (hFix :
      checkTauFixes D_tau (evalJet2 tAp kronBx kronBq) (evalJet2 tAz kronBx kronBq)
        kronBx kronBq (mkVxPows kronBx) A (evalOpJet A kronBx kronBq) = true) :
    let S := mkTauFixPolys D_tau tAp tAz A
    let ev := bEvalRing (WeylLoc K) (X K) (Q K)
    ev S.s20 = 0 ∧ ev S.s11 = 0 ∧ ev S.s02 = 0 ∧
    ev S.s10 = 0 ∧ ev S.s01 = 0 ∧ ev S.s00 = 0 := by
  have hd := tauDataBounded_of_bool hTauBd
  rcases gamma_bounds hd with ⟨⟨dg20, lg20⟩, ⟨dg11, lg11⟩, ⟨dg02, lg02⟩⟩
  unfold checkQuadOpBounded at hABd
  simp only [Bool.and_eq_true] at hABd
  rcases hABd with ⟨⟨⟨⟨⟨ba20, ba11⟩, ba02⟩, ba10⟩, ba01⟩, ba00⟩
  have ja20 := polyJet2Bounded_of_bool ba20
  have ja11 := polyJet2Bounded_of_bool ba11
  have ja02 := polyJet2Bounded_of_bool ba02
  have ja10 := polyJet2Bounded_of_bool ba10
  have ja01 := polyJet2Bounded_of_bool ba01
  have ja00 := polyJet2Bounded_of_bool ba00
  have ja20_dv : bDegQLe 22 A.a20 := ja20.dv
  have ja11_dv : bDegQLe 22 A.a11 := ja11.dv
  have ja02_dv : bDegQLe 22 A.a02 := ja02.dv
  have ja10_dv : bDegQLe 22 A.a10 := ja10.dv
  have ja01_dv : bDegQLe 22 A.a01 := ja01.dv
  have ja00_dv : bDegQLe 22 A.a00 := ja00.dv
  have ja20_lv : bL1 A.a20 ≤ kronBoundJet := ja20.lv
  have ja11_lv : bL1 A.a11 ≤ kronBoundJet := ja11.lv
  have ja02_lv : bL1 A.a02 ≤ kronBoundJet := ja02.lv
  have ja10_lv : bL1 A.a10 ≤ kronBoundJet := ja10.lv
  have ja01_lv : bL1 A.a01 ≤ kronBoundJet := ja01.lv
  have ja00_lv : bL1 A.a00 ≤ kronBoundJet := ja00.lv
  have proj_bd : ∀ {f : BPoly}, bL1 f ≤ kronBoundJet → bL1 (bProjT 22 f) ≤ tauProjBound := by
    intro f hf
    exact Int.le_trans (bL1_bProjT 22 f)
      (Int.mul_le_mul_of_nonneg_left hf (intPowNat_nonneg (by decide) 22))
  have lta20 := proj_bd ja20_lv
  have lta11 := proj_bd ja11_lv
  have lta02 := proj_bd ja02_lv
  have lta10 := proj_bd ja10_lv
  have lta01 := proj_bd ja01_lv
  have lta00 := proj_bd ja00_lv
  have dta20 := bDegQLe_bProjT 22 A.a20
  have dta11 := bDegQLe_bProjT 22 A.a11
  have dta02 := bDegQLe_bProjT 22 A.a02
  have dta10 := bDegQLe_bProjT 22 A.a10
  have dta01 := bDegQLe_bProjT 22 A.a01
  have dta00 := bDegQLe_bProjT 22 A.a00
  have mul_proj : ∀ {P Q : BPoly} {c C : Int},
      0 ≤ C → bL1 P ≤ c → bL1 Q ≤ C → bL1 (bMul P Q) ≤ c * C := by
    intro P Q c C hC hP hQ
    exact Int.le_trans (bL1_bMul P Q)
      (Int.mul_le_mul hP hQ (bL1_nonneg Q) (Int.le_trans (bL1_nonneg P) hP))
  have hP0 : 0 ≤ tauProjBound :=
    Int.mul_nonneg (intPowNat_nonneg (by decide) 22)
      (intPowNat_nonneg (intPowNat_nonneg (by decide) 48) 10)
  have hJ0 : 0 ≤ kronBoundJet := intPowNat_nonneg (intPowNat_nonneg (by decide) 48) 10
  have hS0 : 0 ≤ tauBoundSmall := intPowNat_nonneg (intPowNat_nonneg (by decide) 45) 4
  unfold checkTauFixes at hFix
  simp only [Bool.and_eq_true, beq_iff_eq] at hFix
  rcases hFix with ⟨⟨⟨⟨⟨e20, e11⟩, e02⟩, e10⟩, e01⟩, e00⟩
  have hxp := mkVxPows_spec kronBx
  rcases hxp with ⟨_, hx2, hx4, hx6, hx7, hx8, hx9, hx10, hx16, hx22, hx24, hx26, hx30, hx32, hx38⟩
  dsimp only [mkTauFixPolys]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `s20`
    apply bEvalRing_eq_zero_of_kron (WeylLoc K) (X K) (Q K) kronM_pos
    · exact bDegQLe_mono (by decide : 22 ≤ kronDq)
        (bDegQLe_bSub dta20 (bDegQLe_bShiftX 22 ja20.dv))
    · have h1 := bL1_bSub (bProjT 22 A.a20) (bShiftX 22 A.a20)
      rw [bL1_bShiftX] at h1
      have hlt : tauProjBound + kronBoundJet < kronM := by decide
      omega
    · change bEval _ kronBx kronBq = 0
      rw [← bEvalRing_int, bEvalRing_bSub, bEvalRing_bShiftX,
        bEvalRing_int, bEvalRing_int, bEval_bProjT]
      dsimp only [evalOpJet, evalJet2, mkPolyJet2] at e20
      rw [hx22] at e20
      rw [← e20]
  · -- `s11`
    apply bEvalRing_eq_zero_of_kron (WeylLoc K) (X K) (Q K) kronM_pos
    · exact bDegQLe_mono (by decide : 22 ≤ kronDq)
        (bDegQLe_bSub (bDegQLe_bSub (bDegQLe_bScale 4 dta20) (bDegQLe_bShiftX 2 dta11))
          (bDegQLe_bShiftX 24 ja11.dv))
    · have h1 := bL1_bSub (bSub (bScale 4 (bProjT 22 A.a20)) (bShiftX 2 (bProjT 22 A.a11)))
          (bShiftX 24 A.a11)
      have h2 := bL1_bSub (bScale 4 (bProjT 22 A.a20)) (bShiftX 2 (bProjT 22 A.a11))
      rw [bL1_bShiftX] at h1
      rw [bL1_bScale, bL1_bShiftX] at h2
      have h4 : ((4 : Int).natAbs : Int) = 4 := rfl
      rw [h4] at h2
      have hlt : 5 * tauProjBound + kronBoundJet < kronM := by decide
      omega
    · change bEval _ kronBx kronBq = 0
      rw [← bEvalRing_int, bEvalRing_bSub, bEvalRing_bSub, bEvalRing_bScale,
        bEvalRing_bShiftX, bEvalRing_bShiftX,
        bEvalRing_int, bEvalRing_int, bEvalRing_int, bEval_bProjT, bEval_bProjT]
      dsimp only [evalOpJet, evalJet2, mkPolyJet2] at e11
      rw [hx2, hx24] at e11
      rw [← e11]; push_cast; ring
  · -- `s02`
    apply bEvalRing_eq_zero_of_kron (WeylLoc K) (X K) (Q K) kronM_pos
    · exact bDegQLe_mono (by decide : 22 ≤ kronDq)
        (bDegQLe_bSub
          (bDegQLe_bAdd (bDegQLe_bSub (bDegQLe_bScale 4 dta20) (bDegQLe_bScale 2 (bDegQLe_bShiftX 2 dta11)))
            (bDegQLe_bShiftX 4 dta02))
          (bDegQLe_bShiftX 26 ja02.dv))
    · have h1 := bL1_bSub
          (bAdd (bSub (bScale 4 (bProjT 22 A.a20)) (bScale 2 (bShiftX 2 (bProjT 22 A.a11))))
                (bShiftX 4 (bProjT 22 A.a02)))
          (bShiftX 26 A.a02)
      have h2 := bL1_bAdd
          (bSub (bScale 4 (bProjT 22 A.a20)) (bScale 2 (bShiftX 2 (bProjT 22 A.a11))))
          (bShiftX 4 (bProjT 22 A.a02))
      have h3 := bL1_bSub (bScale 4 (bProjT 22 A.a20)) (bScale 2 (bShiftX 2 (bProjT 22 A.a11)))
      rw [bL1_bShiftX] at h1
      rw [bL1_bShiftX] at h2
      rw [bL1_bScale, bL1_bScale, bL1_bShiftX] at h3
      have h4 : ((4 : Int).natAbs : Int) = 4 := rfl
      have h2a : ((2 : Int).natAbs : Int) = 2 := rfl
      rw [h4, h2a] at h3
      have hlt : 7 * tauProjBound + kronBoundJet < kronM := by decide
      omega
    · change bEval _ kronBx kronBq = 0
      rw [← bEvalRing_int, bEvalRing_bSub, bEvalRing_bAdd, bEvalRing_bSub,
        bEvalRing_bScale, bEvalRing_bScale, bEvalRing_bShiftX, bEvalRing_bShiftX, bEvalRing_bShiftX,
        bEvalRing_int, bEvalRing_int, bEvalRing_int, bEvalRing_int,
        bEval_bProjT, bEval_bProjT, bEval_bProjT]
      dsimp only [evalOpJet, evalJet2, mkPolyJet2] at e02
      rw [hx2, hx4, hx26] at e02
      rw [← e02]; push_cast; ring
  · -- `s10`
    apply bEvalRing_eq_zero_of_kron (WeylLoc K) (X K) (Q K) kronM_pos
    · apply bDegQLe_mono (by decide : 29 ≤ kronDq)
      exact bDegQLe_bSub
        (bDegQLe_bSub
          (bDegQLe_bSub (bDegQLe_bScale (-2) (bDegQLe_bMul hd.ap_dv dta20))
            (bDegQLe_bShiftX 2 (bDegQLe_bMul hd.az_dv dta11)))
          (bDegQLe_mono (by decide : 22 ≤ 29) (bDegQLe_bScale D_tau (bDegQLe_bShiftX 8 dta10))))
        (bDegQLe_mono (by decide : 22 ≤ 29) (bDegQLe_bScale D_tau (bDegQLe_bShiftX 30 ja10.dv)))
    · have h1 := bL1_bSub
          (bSub (bSub (bScale (-2) (bMul tAp (bProjT 22 A.a20)))
                      (bShiftX 2 (bMul tAz (bProjT 22 A.a11))))
                (bScale D_tau (bShiftX 8 (bProjT 22 A.a10))))
          (bScale D_tau (bShiftX 30 A.a10))
      have h2 := bL1_bSub
          (bSub (bScale (-2) (bMul tAp (bProjT 22 A.a20)))
                (bShiftX 2 (bMul tAz (bProjT 22 A.a11))))
          (bScale D_tau (bShiftX 8 (bProjT 22 A.a10)))
      have h3 := bL1_bSub
          (bScale (-2) (bMul tAp (bProjT 22 A.a20)))
          (bShiftX 2 (bMul tAz (bProjT 22 A.a11)))
      rw [bL1_bScale, bL1_bShiftX] at h1
      rw [bL1_bScale, bL1_bShiftX] at h2
      rw [bL1_bScale, bL1_bShiftX] at h3
      have hm2a : (((-2 : Int).natAbs : Int)) = 2 := rfl
      rw [hm2a] at h3
      have p1 := mul_proj hP0 hd.ap_lv lta20
      have p2 := mul_proj hP0 hd.az_lv lta11
      have p3 : (D_tau.natAbs : Int) * bL1 (bProjT 22 A.a10) ≤ tauBoundSmall * tauProjBound :=
        Int.mul_le_mul hd.d_bd lta10 (bL1_nonneg _) hS0
      have p4 : (D_tau.natAbs : Int) * bL1 A.a10 ≤ tauBoundSmall * kronBoundJet :=
        Int.mul_le_mul hd.d_bd ja10_lv (bL1_nonneg _) hS0
      have hlt : 4 * (tauBoundSmall * tauProjBound) + tauBoundSmall * kronBoundJet < kronM := by
        decide
      omega
    · change bEval _ kronBx kronBq = 0
      rw [← bEvalRing_int, bEvalRing_bSub, bEvalRing_bSub, bEvalRing_bSub,
        bEvalRing_bScale, bEvalRing_bShiftX, bEvalRing_bScale, bEvalRing_bShiftX,
        bEvalRing_bScale, bEvalRing_bShiftX,
        bEvalRing_bMul Int (Int.mul_comm kronBx kronBq),
        bEvalRing_bMul Int (Int.mul_comm kronBx kronBq)]
      simp only [bEvalRing_int, bEval_bProjT]
      dsimp only [evalOpJet, evalJet2, mkPolyJet2] at e10
      rw [hx2, hx8, hx30] at e10
      rw [← e10]; push_cast; ring
  · -- `s01`
    apply bEvalRing_eq_zero_of_kron (WeylLoc K) (X K) (Q K) kronM_pos
    · have hc_deg : bDegQLe 6 (bAdd (bShiftX 7 (bConst (-4 * D_tau))) (bScale (-4) tAp)) := by
        apply bDegQLe_bAdd
        · apply bDegQLe_bShiftX 7
          intro r hr; simp [bConst] at hr; subst hr; simp
        · exact bDegQLe_bScale (-4) hd.ap_dv
      apply bDegQLe_mono (by decide : 29 ≤ kronDq)
      exact bDegQLe_bSub
        (bDegQLe_bAdd
          (bDegQLe_bSub
            (bDegQLe_bAdd
              (bDegQLe_bAdd (bDegQLe_bMul hc_deg dta20)
                (bDegQLe_bShiftX 2 (bDegQLe_bMul (bDegQLe_bSub hd.ap_dv (bDegQLe_bScale 2 hd.az_dv)) dta11)))
              (bDegQLe_bScale 2 (bDegQLe_bShiftX 4 (bDegQLe_bMul hd.az_dv dta02))))
            (bDegQLe_mono (by decide : 22 ≤ 29) (bDegQLe_bScale (2 * D_tau) (bDegQLe_bShiftX 8 dta10))))
          (bDegQLe_mono (by decide : 22 ≤ 29) (bDegQLe_bScale D_tau (bDegQLe_bShiftX 10 dta01))))
        (bDegQLe_mono (by decide : 22 ≤ 29) (bDegQLe_bScale D_tau (bDegQLe_bShiftX 32 ja01.dv)))
    · let t1 := bMul (bAdd (bShiftX 7 (bConst (-4 * D_tau))) (bScale (-4) tAp)) (bProjT 22 A.a20)
      let t2 := bShiftX 2 (bMul (bSub tAp (bScale 2 tAz)) (bProjT 22 A.a11))
      let t3 := bScale 2 (bShiftX 4 (bMul tAz (bProjT 22 A.a02)))
      let t4 := bScale (2 * D_tau) (bShiftX 8 (bProjT 22 A.a10))
      let t5 := bScale D_tau (bShiftX 10 (bProjT 22 A.a01))
      let t6 := bScale D_tau (bShiftX 32 A.a01)
      have hsum : bL1 (bSub (bAdd (bSub (bAdd (bAdd t1 t2) t3) t4) t5) t6) ≤
          bL1 t1 + bL1 t2 + bL1 t3 + bL1 t4 + bL1 t5 + bL1 t6 := by
        have a1 := bL1_bSub (bAdd (bSub (bAdd (bAdd t1 t2) t3) t4) t5) t6
        have a2 := bL1_bAdd (bSub (bAdd (bAdd t1 t2) t3) t4) t5
        have a3 := bL1_bSub (bAdd (bAdd t1 t2) t3) t4
        have a4 := bL1_bAdd (bAdd t1 t2) t3
        have a5 := bL1_bAdd t1 t2
        omega
      have lt1 : bL1 t1 ≤ (8 * tauBoundSmall) * tauProjBound := by
        apply mul_proj hP0 _ lta20
        have b1 := bL1_bAdd (bShiftX 7 (bConst (-4 * D_tau))) (bScale (-4) tAp)
        rw [bL1_bShiftX, bL1_bScale] at b1
        have bc : bL1 (bConst (-4 * D_tau)) = 4 * (D_tau.natAbs : Int) := by
          simp [bConst, bL1, uL1, int_natAbs_mul]
        have hm4 : (((-4 : Int).natAbs : Int)) = 4 := rfl
        rw [bc, hm4] at b1
        have := hd.d_bd; have := hd.ap_lv; omega
      have lt2 : bL1 t2 ≤ (3 * tauBoundSmall) * tauProjBound := by
        dsimp [t2]; rw [bL1_bShiftX]
        apply mul_proj hP0 _ lta11
        have b1 := bL1_bSub tAp (bScale 2 tAz)
        rw [bL1_bScale] at b1
        have h2a : ((2 : Int).natAbs : Int) = 2 := rfl
        rw [h2a] at b1
        have := hd.ap_lv; have := hd.az_lv; omega
      have lt3 : bL1 t3 ≤ 2 * (tauBoundSmall * tauProjBound) := by
        dsimp [t3]; rw [bL1_bScale, bL1_bShiftX]
        have h2a : ((2 : Int).natAbs : Int) = 2 := rfl
        rw [h2a]
        have p := mul_proj hP0 hd.az_lv lta02
        omega
      have lt4 : bL1 t4 ≤ (2 * tauBoundSmall) * tauProjBound := by
        dsimp [t4]; rw [bL1_bScale, bL1_bShiftX, int_natAbs_mul]
        have h2a : ((2 : Int).natAbs : Int) = 2 := rfl
        rw [h2a]
        exact Int.mul_le_mul (by have := hd.d_bd; omega) lta10 (bL1_nonneg _) (by omega)
      have lt5 : bL1 t5 ≤ tauBoundSmall * tauProjBound := by
        dsimp [t5]; rw [bL1_bScale, bL1_bShiftX]
        exact Int.mul_le_mul hd.d_bd lta01 (bL1_nonneg _) hS0
      have lt6 : bL1 t6 ≤ tauBoundSmall * kronBoundJet := by
        dsimp [t6]; rw [bL1_bScale, bL1_bShiftX]
        exact Int.mul_le_mul hd.d_bd ja01_lv (bL1_nonneg _) hS0
      have hlt : 16 * (tauBoundSmall * tauProjBound) + tauBoundSmall * kronBoundJet < kronM := by
        decide
      have hlin1 : (8 * tauBoundSmall) * tauProjBound = 8 * (tauBoundSmall * tauProjBound) := by ring
      have hlin2 : (3 * tauBoundSmall) * tauProjBound = 3 * (tauBoundSmall * tauProjBound) := by ring
      have hlin3 : (2 * tauBoundSmall) * tauProjBound = 2 * (tauBoundSmall * tauProjBound) := by ring
      dsimp only [t1, t2, t3, t4, t5, t6] at hsum lt1 lt2 lt3 lt4 lt5 lt6
      omega
    · change bEval _ kronBx kronBq = 0
      simp only [← bEvalRing_int kronBx kronBq, bEvalRing_bSub, bEvalRing_bAdd,
        bEvalRing_bScale, bEvalRing_bShiftX, bEvalRing_bConst,
        bEvalRing_bMul Int (Int.mul_comm kronBx kronBq)]
      simp only [bEvalRing_int, bEval_bProjT]
      dsimp only [evalOpJet, evalJet2, mkPolyJet2] at e01
      rw [hx2, hx4, hx7, hx8, hx10, hx32] at e01
      rw [← e01]; push_cast; ring
  · -- `s00`
    apply bEvalRing_eq_zero_of_kron (WeylLoc K) (X K) (Q K) kronM_pos
    · apply bDegQLe_mono (by decide : 36 ≤ kronDq)
      exact bDegQLe_bSub
        (bDegQLe_bAdd
          (bDegQLe_bAdd
            (bDegQLe_bAdd
              (bDegQLe_bAdd (bDegQLe_bAdd (bDegQLe_bMul dg20 dta20) (bDegQLe_bMul dg11 dta11))
                (bDegQLe_bMul dg02 dta02))
              (bDegQLe_mono (by decide : 29 ≤ 36)
                (bDegQLe_bScale D_tau (bDegQLe_bShiftX 8 (bDegQLe_bMul hd.ap_dv dta10)))))
            (bDegQLe_mono (by decide : 29 ≤ 36)
              (bDegQLe_bScale D_tau (bDegQLe_bShiftX 10 (bDegQLe_bMul hd.az_dv dta01)))))
          (bDegQLe_mono (by decide : 22 ≤ 36)
            (bDegQLe_bScale (D_tau * D_tau) (bDegQLe_bShiftX 16 dta00))))
        (bDegQLe_mono (by decide : 22 ≤ 36)
          (bDegQLe_bScale (D_tau * D_tau) (bDegQLe_bShiftX 38 ja00.dv)))
    · let t1 := bMul (mkGamma20 D_tau tAp) (bProjT 22 A.a20)
      let t2 := bMul (mkGamma11 D_tau tAp tAz) (bProjT 22 A.a11)
      let t3 := bMul (mkGamma02 D_tau tAz) (bProjT 22 A.a02)
      let t4 := bScale D_tau (bShiftX 8 (bMul tAp (bProjT 22 A.a10)))
      let t5 := bScale D_tau (bShiftX 10 (bMul tAz (bProjT 22 A.a01)))
      let t6 := bScale (D_tau * D_tau) (bShiftX 16 (bProjT 22 A.a00))
      let t7 := bScale (D_tau * D_tau) (bShiftX 38 A.a00)
      have hsum : bL1 (bSub (bAdd (bAdd (bAdd (bAdd (bAdd t1 t2) t3) t4) t5) t6) t7) ≤
          bL1 t1 + bL1 t2 + bL1 t3 + bL1 t4 + bL1 t5 + bL1 t6 + bL1 t7 := by
        have a1 := bL1_bSub (bAdd (bAdd (bAdd (bAdd (bAdd t1 t2) t3) t4) t5) t6) t7
        have a2 := bL1_bAdd (bAdd (bAdd (bAdd (bAdd t1 t2) t3) t4) t5) t6
        have a3 := bL1_bAdd (bAdd (bAdd (bAdd t1 t2) t3) t4) t5
        have a4 := bL1_bAdd (bAdd (bAdd t1 t2) t3) t4
        have a5 := bL1_bAdd (bAdd t1 t2) t3
        have a6 := bL1_bAdd t1 t2
        omega
      have lt1 : bL1 t1 ≤ tauGammaBound * tauProjBound := mul_proj hP0 lg20 lta20
      have lt2 : bL1 t2 ≤ tauGammaBound * tauProjBound := mul_proj hP0 lg11 lta11
      have lt3 : bL1 t3 ≤ tauGammaBound * tauProjBound := mul_proj hP0 lg02 lta02
      have hd2 : ((D_tau * D_tau).natAbs : Int) ≤ tauBoundSmall * tauBoundSmall := by
        rw [int_natAbs_mul]
        exact Int.mul_le_mul hd.d_bd hd.d_bd (Int.natCast_nonneg _) hS0
      have hS2 : 0 ≤ tauBoundSmall * tauBoundSmall := Int.mul_nonneg hS0 hS0
      have lt4 : bL1 t4 ≤ (tauBoundSmall * tauBoundSmall) * tauProjBound := by
        dsimp [t4]; rw [bL1_bScale, bL1_bShiftX]
        have p := mul_proj hP0 hd.ap_lv lta10
        calc (D_tau.natAbs : Int) * bL1 (bMul tAp (bProjT 22 A.a10))
            ≤ tauBoundSmall * (tauBoundSmall * tauProjBound) :=
              Int.mul_le_mul hd.d_bd p (bL1_nonneg _) hS0
          _ = (tauBoundSmall * tauBoundSmall) * tauProjBound := by ring
      have lt5 : bL1 t5 ≤ (tauBoundSmall * tauBoundSmall) * tauProjBound := by
        dsimp [t5]; rw [bL1_bScale, bL1_bShiftX]
        have p := mul_proj hP0 hd.az_lv lta01
        calc (D_tau.natAbs : Int) * bL1 (bMul tAz (bProjT 22 A.a01))
            ≤ tauBoundSmall * (tauBoundSmall * tauProjBound) :=
              Int.mul_le_mul hd.d_bd p (bL1_nonneg _) hS0
          _ = (tauBoundSmall * tauBoundSmall) * tauProjBound := by ring
      have lt6 : bL1 t6 ≤ (tauBoundSmall * tauBoundSmall) * tauProjBound := by
        dsimp [t6]; rw [bL1_bScale, bL1_bShiftX]
        exact Int.mul_le_mul hd2 lta00 (bL1_nonneg _) hS2
      have lt7 : bL1 t7 ≤ (tauBoundSmall * tauBoundSmall) * kronBoundJet := by
        dsimp [t7]; rw [bL1_bScale, bL1_bShiftX]
        exact Int.mul_le_mul hd2 ja00_lv (bL1_nonneg _) hS2
      have hlt : 3 * (tauGammaBound * tauProjBound) +
          3 * ((tauBoundSmall * tauBoundSmall) * tauProjBound) +
          (tauBoundSmall * tauBoundSmall) * kronBoundJet < kronM := by decide
      dsimp only [t1, t2, t3, t4, t5, t6, t7] at hsum lt1 lt2 lt3 lt4 lt5 lt6 lt7
      omega
    · change bEval _ kronBx kronBq = 0
      dsimp only [mkGamma20, mkGamma11, mkGamma02]
      simp only [← bEvalRing_int kronBx kronBq, bEvalRing_bSub, bEvalRing_bAdd,
        bEvalRing_bScale, bEvalRing_bShiftX,
        bEvalRing_bMul Int (Int.mul_comm kronBx kronBq)]
      simp only [bEvalRing_int, bEval_bProjT]
      dsimp only [evalOpJet, evalJet2, mkPolyJet2] at e00
      rw [hx2, hx4, hx6, hx7, hx8, hx9, hx10, hx16, hx38] at e00
      rw [← e00]; push_cast; ring

private theorem cleared_tau_monomials (K : Type*) [Field K] [CharZero K]
    {D_tau : Int} (hd : D_tau ≠ 0) (tAp tAz : BPoly) :
    let u := tauU K D_tau
    let x := X K
    let p := P K
    let z := Z K
    let tp := tauImgP K D_tau tAp
    let tz := tauImgZ K D_tau tAz
    let ev := bEvalRing (WeylLoc K) (X K) (Q K)
    ((u * u * x ^ 16) * tz =
      ((u * x ^ 6) * (u * x ^ 10)) * z + u * x ^ 10 * ev tAz) ∧
    ((u * u * x ^ 16) * tp =
      ((u * x ^ 8) * (-(u * x ^ 8))) * p + ((u * x ^ 6) * (-(2 * u * x ^ 8))) * z +
      u * x ^ 8 * ev tAp) ∧
    ((u * u * x ^ 16) * (tz * tz) =
      ((u * u * x ^ 12) * x ^ 4) * (z * z) + ((u * x ^ 6) * (2 * x ^ 4 * ev tAz)) * z +
      ev (mkGamma02 D_tau tAz)) ∧
    ((u * u * x ^ 16) * (tp * tz) =
      ((u * u * x ^ 14) * (- x ^ 2)) * (p * z) + ((u * u * x ^ 12) * (-(2 * x ^ 2))) * (z * z) +
      ((u * x ^ 8) * (-(x ^ 2 * ev tAz))) * p +
      ((u * x ^ 6) * (x ^ 2 * (ev tAp - 2 * ev tAz))) * z +
      ev (mkGamma11 D_tau tAp tAz)) ∧
    ((u * u * x ^ 16) * (tp * tp) =
      (u * u * x ^ 16) * (p * p) + ((u * u * x ^ 14) * 4) * (p * z) +
      ((u * u * x ^ 12) * 4) * (z * z) + ((u * x ^ 8) * (-(2 * ev tAp))) * p +
      ((u * x ^ 6) * (-(4 * u * x ^ 7) - 4 * ev tAp)) * z +
      ev (mkGamma20 D_tau tAp)) := by
  let xu : xqSubring K := ⟨tauU K D_tau, InXQ.algMap _⟩
  let xuInv : xqSubring K := ⟨tauUInv K D_tau, InXQ.algMap _⟩
  let xx : xqSubring K := ⟨X K, InXQ.x⟩
  let xxInv : xqSubring K := ⟨XInv K, InXQ.xInv⟩
  let eAp : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) tAp, InXQ.ev _⟩
  let eApX : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) (bDerivX tAp), InXQ.ev _⟩
  let eApQ : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) (bDerivQ tAp), InXQ.ev _⟩
  let eAz : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) tAz, InXQ.ev _⟩
  let eAzX : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) (bDerivX tAz), InXQ.ev _⟩
  let eAzQ : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) (bDerivQ tAz), InXQ.ev _⟩
  have hu_eq : xu * xuInv = 1 := Subtype.ext (by simp [xu, xuInv, tauU_mul_tauUInv K hd])
  have hx_eq : xx * xxInv = 1 := Subtype.ext (by simp [xx, xxInv, X_mul_XInv K])
  rcases clear_ux_relations hu_eq hx_eq with
    ⟨_, _, _, cx2, cx3, cx4, cu6, cu7, cu8, cu9, cu10, cu2_12, cu2_14, cu2_16⟩
  have coe_eq : ∀ {a b : xqSubring K}, a = b →
      (xqSubring K).subtype a = (xqSubring K).subtype b :=
    congrArg (xqSubring K).subtype
  have hDcast : (D_tau : WeylLoc K) = tauU K D_tau := (tauU_eq_intCast K D_tau).symm
  have hPF : P K * (tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) tAz) =
      (tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) tAz) * P K +
      tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivX tAz) -
      (6 : Nat) * tauUInv K D_tau * (XInv K) ^ (6 + 1) *
        bEvalRing (WeylLoc K) (X K) (Q K) tAz :=
    P_mul_uInv_XInv_pow_ev K D_tau 6 tAz
  have hPE : P K * (tauUInv K D_tau * (XInv K) ^ 8 * bEvalRing (WeylLoc K) (X K) (Q K) tAp) =
      (tauUInv K D_tau * (XInv K) ^ 8 * bEvalRing (WeylLoc K) (X K) (Q K) tAp) * P K +
      tauUInv K D_tau * (XInv K) ^ 8 * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivX tAp) -
      (8 : Nat) * tauUInv K D_tau * (XInv K) ^ (8 + 1) *
        bEvalRing (WeylLoc K) (X K) (Q K) tAp :=
    P_mul_uInv_XInv_pow_ev K D_tau 8 tAp
  have hZF : Z K * (tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) tAz) =
      (tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) tAz) * Z K +
      tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivQ tAz) :=
    Z_mul_uInv_XInv_pow_ev K D_tau 6 tAz
  have hZE : Z K * (tauUInv K D_tau * (XInv K) ^ 8 * bEvalRing (WeylLoc K) (X K) (Q K) tAp) =
      (tauUInv K D_tau * (XInv K) ^ 8 * bEvalRing (WeylLoc K) (X K) (Q K) tAp) * Z K +
      tauUInv K D_tau * (XInv K) ^ 8 * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivQ tAp) :=
    Z_mul_uInv_XInv_pow_ev K D_tau 8 tAp
  have hZX2 : Z K * (XInv K) ^ 2 = (XInv K) ^ 2 * Z K :=
    ((Commute.pow_left (XInv_mul_Z K) 2).symm).eq
  have hZ2X2 : Z K * (2 * (XInv K) ^ 2) = (2 * (XInv K) ^ 2) * Z K := by
    calc Z K * (2 * (XInv K) ^ 2) = (Z K * 2) * (XInv K) ^ 2 := (mul_assoc _ _ _).symm
      _ = 2 * (Z K * (XInv K) ^ 2) := by rw [← comm_two_loc (Z K), mul_assoc]
      _ = (2 * (XInv K) ^ 2) * Z K := by rw [hZX2, mul_assoc]
  have hP2X2 : P K * (2 * (XInv K) ^ 2) = (2 * (XInv K) ^ 2) * P K - 4 * (XInv K) ^ 3 := by
    have hp2 := P_mul_XInv_pow K 2
    simp only [Nat.cast_ofNat] at hp2
    calc P K * (2 * (XInv K) ^ 2) = (P K * 2) * (XInv K) ^ 2 := (mul_assoc _ _ _).symm
      _ = 2 * (P K * (XInv K) ^ 2) := by rw [← comm_two_loc (P K), mul_assoc]
      _ = (2 * (XInv K) ^ 2) * P K - (2 * 2) * (XInv K) ^ 3 := by
          rw [hp2, mul_sub]; simp only [mul_assoc]
      _ = (2 * (XInv K) ^ 2) * P K - 4 * (XInv K) ^ 3 := by
          have h22 : (2 : WeylLoc K) * 2 = 4 := by norm_num
          rw [h22]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `cleared_tz`
    dsimp [tauImgZ]
    rw [mul_add]
    congr 1
    · have hc := coe_eq (by ring : xu * xu * xx ^ 16 = (xu * xx ^ 6) * (xu * xx ^ 10))
      simp only [map_mul, map_pow, Subring.subtype_apply, xu, xx] at hc
      rw [hc]
    · have hc := coe_eq (by
        calc (xu * xu * xx ^ 16) * (xuInv * xxInv ^ 6 * eAz)
            = ((xu ^ 2 * xx ^ 16) * (xuInv * xxInv ^ 6)) * eAz := by ring
          _ = xu * xx ^ 10 * eAz := by rw [cu6])
      simp only [map_mul, map_pow, Subring.subtype_apply, xu, xuInv, xx, xxInv, eAz] at hc
      exact hc
  · -- 2. `cleared_tp`
    dsimp [tauImgP]
    rw [mul_add, mul_sub]
    have c1 := coe_eq (by ring : -(xu * xu * xx ^ 16) = (xu * xx ^ 8) * (-(xu * xx ^ 8)))
    have c2 := coe_eq (by
      calc -((xu * xu * xx ^ 16) * (2 * xxInv ^ 2))
          = -2 * ((xu ^ 2 * xx ^ 16) * xxInv ^ 2) := by ring
        _ = (xu * xx ^ 6) * (-(2 * xu * xx ^ 8)) := by rw [cx2]; ring)
    have c3 := coe_eq (by
      calc (xu * xu * xx ^ 16) * (xuInv * xxInv ^ 8 * eAp)
          = ((xu ^ 2 * xx ^ 16) * (xuInv * xxInv ^ 8)) * eAp := by ring
        _ = xu * xx ^ 8 * eAp := by rw [cu8])
    simp only [map_mul, map_neg, map_pow, map_ofNat, Subring.subtype_apply,
      xu, xuInv, xx, xxInv, eAp] at c1 c2 c3
    rw [mul_neg (tauU K D_tau * tauU K D_tau * (X K) ^ 16) (P K),
      ← neg_mul (tauU K D_tau * tauU K D_tau * (X K) ^ 16) (P K), c1,
      ← mul_assoc (tauU K D_tau * tauU K D_tau * (X K) ^ 16) (2 * (XInv K) ^ 2) (Z K),
      sub_eq_add_neg, ← neg_mul ((tauU K D_tau * tauU K D_tau * (X K) ^ 16) * (2 * (XInv K) ^ 2)),
      c2, c3]
  · -- 3. `cleared_tz_sq`
    let F := tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) tAz
    have hexpand : tauImgZ K D_tau tAz * tauImgZ K D_tau tAz =
        Z K * Z K + (F + F) * Z K +
        (tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivQ tAz) + F * F) := by
      change (Z K + F) * (Z K + F) = _
      rw [mul_add, add_mul, add_mul, hZF]
      simp only [add_mul]
      abel
    rw [hexpand, mul_add, mul_add]
    have c1 := coe_eq (by ring : xu * xu * xx ^ 16 = (xu * xu * xx ^ 12) * xx ^ 4)
    have c2 := coe_eq (by
      calc (xu * xu * xx ^ 16) * (xuInv * xxInv ^ 6 * eAz + xuInv * xxInv ^ 6 * eAz)
          = 2 * (((xu ^ 2 * xx ^ 16) * (xuInv * xxInv ^ 6)) * eAz) := by ring
        _ = (xu * xx ^ 6) * (2 * xx ^ 4 * eAz) := by rw [cu6]; ring)
    have c3 := coe_eq (by
      calc (xu * xu * xx ^ 16) * (xuInv * xxInv ^ 6 * eAzQ + (xuInv * xxInv ^ 6 * eAz) * (xuInv * xxInv ^ 6 * eAz))
          = ((xu ^ 2 * xx ^ 16) * (xuInv * xxInv ^ 6)) * eAzQ +
            ((xu ^ 2 * xx ^ 16) * (xuInv ^ 2 * xxInv ^ 12)) * (eAz * eAz) := by ring
        _ = xu * (xx ^ 10 * eAzQ) + xx ^ 4 * (eAz * eAz) := by rw [cu6, cu2_12]; ring)
    simp only [map_mul, map_add, map_pow, map_ofNat, Subring.subtype_apply,
      xu, xuInv, xx, xxInv, eAz, eAzQ] at c1 c2 c3
    dsimp [mkGamma02]
    rw [bEvalRing_bAdd, bEvalRing_bScale, bEvalRing_bShiftX, bEvalRing_bShiftX,
      bEvalRing_bMul (WeylLoc K) (X_mul_Q K), hDcast,
      ← mul_assoc (tauU K D_tau * tauU K D_tau * (X K) ^ 16) (F + F) (Z K)]
    dsimp only [F]
    rw [c2, c3, c1]
  · -- 4. `cleared_tp_tz`
    let E := tauUInv K D_tau * (XInv K) ^ 8 * bEvalRing (WeylLoc K) (X K) (Q K) tAp
    let F := tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) tAz
    have hhexp : tauImgP K D_tau tAp * tauImgZ K D_tau tAz =
        -(P K * Z K) + (-(2 * (XInv K) ^ 2)) * (Z K * Z K) + (-F) * P K +
        (E - 2 * (XInv K) ^ 2 * F) * Z K +
        (-(tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivX tAz)) +
          (6 : Nat) * tauUInv K D_tau * (XInv K) ^ (6 + 1) *
            bEvalRing (WeylLoc K) (X K) (Q K) tAz -
          2 * (XInv K) ^ 2 *
            (tauUInv K D_tau * (XInv K) ^ 6 * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivQ tAz)) +
          E * F) := by
      change (-P K - 2 * (XInv K) ^ 2 * Z K + E) * (Z K + F) = _
      simp only [mul_add, add_mul, sub_mul, neg_mul]
      rw [hPF, mul_assoc (2 * (XInv K) ^ 2) (Z K) F, hZF, mul_add (2 * (XInv K) ^ 2)]
      simp only [mul_assoc]
      dsimp only [F]
      simp only [mul_assoc]
      abel
    rw [hhexp, mul_add, mul_add, mul_add, mul_add]
    rw [mul_neg (tauU K D_tau * tauU K D_tau * (X K) ^ 16) (P K * Z K),
      ← neg_mul (tauU K D_tau * tauU K D_tau * (X K) ^ 16) (P K * Z K),
      ← mul_assoc (tauU K D_tau * tauU K D_tau * (X K) ^ 16) _ (Z K * Z K),
      ← mul_assoc (tauU K D_tau * tauU K D_tau * (X K) ^ 16) _ (P K),
      ← mul_assoc (tauU K D_tau * tauU K D_tau * (X K) ^ 16) _ (Z K)]
    have c1 := coe_eq (by ring : -(xu * xu * xx ^ 16) = (xu * xu * xx ^ 14) * (- xx ^ 2))
    have c2 := coe_eq (by
      calc (xu * xu * xx ^ 16) * (-(2 * xxInv ^ 2))
          = -2 * ((xu ^ 2 * xx ^ 16) * xxInv ^ 2) := by ring
        _ = (xu * xu * xx ^ 12) * (-(2 * xx ^ 2)) := by rw [cx2]; ring)
    have c3 := coe_eq (by
      calc (xu * xu * xx ^ 16) * (-(xuInv * xxInv ^ 6 * eAz))
          = -(((xu ^ 2 * xx ^ 16) * (xuInv * xxInv ^ 6)) * eAz) := by ring
        _ = (xu * xx ^ 8) * (-(xx ^ 2 * eAz)) := by rw [cu6]; ring)
    have c4 := coe_eq (by
      calc (xu * xu * xx ^ 16) * (xuInv * xxInv ^ 8 * eAp - 2 * xxInv ^ 2 * (xuInv * xxInv ^ 6 * eAz))
          = ((xu ^ 2 * xx ^ 16) * (xuInv * xxInv ^ 8)) * eAp -
            2 * (((xu ^ 2 * xx ^ 16) * (xuInv * xxInv ^ 8)) * eAz) := by ring
        _ = (xu * xx ^ 6) * (xx ^ 2 * (eAp - 2 * eAz)) := by rw [cu8]; ring)
    have c5 := coe_eq (by
      calc (xu * xu * xx ^ 16) *
            (-(xuInv * xxInv ^ 6 * eAzX) + (6 : Nat) * xuInv * xxInv ^ (6 + 1) * eAz -
              2 * xxInv ^ 2 * (xuInv * xxInv ^ 6 * eAzQ) +
              (xuInv * xxInv ^ 8 * eAp) * (xuInv * xxInv ^ 6 * eAz))
          = -(((xu ^ 2 * xx ^ 16) * (xuInv * xxInv ^ 6)) * eAzX) +
            6 * (((xu ^ 2 * xx ^ 16) * (xuInv * xxInv ^ 7)) * eAz) -
            2 * (((xu ^ 2 * xx ^ 16) * (xuInv * xxInv ^ 8)) * eAzQ) +
            ((xu ^ 2 * xx ^ 16) * (xuInv ^ 2 * xxInv ^ 14)) * (eAp * eAz) := by push_cast; ring
        _ = (-xu) * (xx ^ 10 * eAzX - (6 : Int) * (xx ^ 9 * eAz)) -
            (2 * xu) * (xx ^ 8 * eAzQ) + xx ^ 2 * (eAp * eAz) := by
            rw [cu6, cu7, cu8, cu2_14]; push_cast; ring)
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat,
      Subring.subtype_apply, Int.cast_ofNat, Nat.cast_ofNat,
      xu, xuInv, xx, xxInv, eAp, eAz, eAzX, eAzQ] at c1 c2 c3 c4 c5
    dsimp [mkGamma11]
    rw [bEvalRing_bAdd, bEvalRing_bSub, bEvalRing_bScale, bEvalRing_bSub,
      bEvalRing_bShiftX, bEvalRing_bScale, bEvalRing_bShiftX,
      bEvalRing_bScale, bEvalRing_bShiftX, bEvalRing_bShiftX,
      bEvalRing_bMul (WeylLoc K) (X_mul_Q K)]
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_ofNat, hDcast]
    dsimp only [E, F]
    rw [c1, c2, c3, c4, c5]
  · -- 5. `cleared_tp_sq`
    let E := tauUInv K D_tau * (XInv K) ^ 8 * bEvalRing (WeylLoc K) (X K) (Q K) tAp
    have hE2X2 : E * (2 * (XInv K) ^ 2) = (2 * (XInv K) ^ 2) * E :=
      ((((InXQ.algMap _).mul (InXQ.xInv.pow 8)).mul (InXQ.ev tAp)).comm
        (InXQ.two.mul (InXQ.xInv.pow 2))).eq
    have hexp2 : tauImgP K D_tau tAp * tauImgP K D_tau tAp =
        P K * P K + (2 * (XInv K) ^ 2 + 2 * (XInv K) ^ 2) * (P K * Z K) +
        ((2 * (XInv K) ^ 2) * (2 * (XInv K) ^ 2)) * (Z K * Z K) +
        (-(E + E)) * P K +
        (-(4 * (XInv K) ^ 3) - (2 * (XInv K) ^ 2) * E - (2 * (XInv K) ^ 2) * E) * Z K +
        (-(tauUInv K D_tau * (XInv K) ^ 8 * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivX tAp)) +
          (8 : Nat) * tauUInv K D_tau * (XInv K) ^ (8 + 1) *
            bEvalRing (WeylLoc K) (X K) (Q K) tAp -
          2 * (XInv K) ^ 2 *
            (tauUInv K D_tau * (XInv K) ^ 8 * bEvalRing (WeylLoc K) (X K) (Q K) (bDerivQ tAp)) +
          E * E) := by
      change (-P K - 2 * (XInv K) ^ 2 * Z K + E) * (-P K - 2 * (XInv K) ^ 2 * Z K + E) = _
      simp only [mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg]
      rw [← mul_assoc (P K) (2 * (XInv K) ^ 2) (Z K), hP2X2, sub_mul,
        mul_assoc (2 * (XInv K) ^ 2) (Z K) (P K), ← P_mul_Z K,
        mul_assoc (2 * (XInv K) ^ 2) (Z K) (2 * (XInv K) ^ 2 * Z K),
        ← mul_assoc (Z K) (2 * (XInv K) ^ 2) (Z K), hZ2X2,
        hPE, mul_assoc (2 * (XInv K) ^ 2) (Z K) E, hZE, mul_add (2 * (XInv K) ^ 2),
        ← mul_assoc E (2 * (XInv K) ^ 2) (Z K), hE2X2]
      simp only [mul_assoc]
      dsimp only [E]
      simp only [mul_assoc]
      abel
    rw [hexp2, mul_add, mul_add, mul_add, mul_add, mul_add]
    rw [← mul_assoc (tauU K D_tau * tauU K D_tau * (X K) ^ 16) (2 * (XInv K) ^ 2 + 2 * (XInv K) ^ 2) (P K * Z K),
      ← mul_assoc (tauU K D_tau * tauU K D_tau * (X K) ^ 16) ((2 * (XInv K) ^ 2) * (2 * (XInv K) ^ 2)) (Z K * Z K),
      ← mul_assoc (tauU K D_tau * tauU K D_tau * (X K) ^ 16) (-(E + E)) (P K),
      ← mul_assoc (tauU K D_tau * tauU K D_tau * (X K) ^ 16) _ (Z K)]
    have c1 := coe_eq (by
      calc (xu * xu * xx ^ 16) * (2 * xxInv ^ 2 + 2 * xxInv ^ 2)
          = 4 * ((xu ^ 2 * xx ^ 16) * xxInv ^ 2) := by ring
        _ = (xu * xu * xx ^ 14) * 4 := by rw [cx2]; ring)
    have c2 := coe_eq (by
      calc (xu * xu * xx ^ 16) * ((2 * xxInv ^ 2) * (2 * xxInv ^ 2))
          = 4 * ((xu ^ 2 * xx ^ 16) * xxInv ^ 4) := by ring
        _ = (xu * xu * xx ^ 12) * 4 := by rw [cx4]; ring)
    have c3 := coe_eq (by
      calc (xu * xu * xx ^ 16) * (-(xuInv * xxInv ^ 8 * eAp + xuInv * xxInv ^ 8 * eAp))
          = -2 * (((xu ^ 2 * xx ^ 16) * (xuInv * xxInv ^ 8)) * eAp) := by ring
        _ = (xu * xx ^ 8) * (-(2 * eAp)) := by rw [cu8]; ring)
    have c4 := coe_eq (by
      calc (xu * xu * xx ^ 16) *
            (-(4 * xxInv ^ 3) - (2 * xxInv ^ 2) * (xuInv * xxInv ^ 8 * eAp) -
              (2 * xxInv ^ 2) * (xuInv * xxInv ^ 8 * eAp))
          = -4 * ((xu ^ 2 * xx ^ 16) * xxInv ^ 3) -
            4 * (((xu ^ 2 * xx ^ 16) * (xuInv * xxInv ^ 10)) * eAp) := by ring
        _ = (xu * xx ^ 6) * (-(4 * xu * xx ^ 7) - 4 * eAp) := by rw [cx3, cu10]; ring)
    have c5 := coe_eq (by
      calc (xu * xu * xx ^ 16) *
            (-(xuInv * xxInv ^ 8 * eApX) + (8 : Nat) * xuInv * xxInv ^ (8 + 1) * eAp -
              2 * xxInv ^ 2 * (xuInv * xxInv ^ 8 * eApQ) +
              (xuInv * xxInv ^ 8 * eAp) * (xuInv * xxInv ^ 8 * eAp))
          = -(((xu ^ 2 * xx ^ 16) * (xuInv * xxInv ^ 8)) * eApX) +
            8 * (((xu ^ 2 * xx ^ 16) * (xuInv * xxInv ^ 9)) * eAp) -
            2 * (((xu ^ 2 * xx ^ 16) * (xuInv * xxInv ^ 10)) * eApQ) +
            ((xu ^ 2 * xx ^ 16) * (xuInv ^ 2 * xxInv ^ 16)) * (eAp * eAp) := by push_cast; ring
        _ = (-xu) * (xx ^ 8 * eApX - (8 : Int) * (xx ^ 7 * eAp)) -
            (2 * xu) * (xx ^ 6 * eApQ) + eAp * eAp := by
            rw [cu8, cu9, cu10, cu2_16]; push_cast; ring)
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat,
      Subring.subtype_apply, Int.cast_ofNat, Nat.cast_ofNat,
      xu, xuInv, xx, xxInv, eAp, eApX, eApQ] at c1 c2 c3 c4 c5
    dsimp [mkGamma20]
    rw [bEvalRing_bAdd, bEvalRing_bSub, bEvalRing_bScale, bEvalRing_bSub,
      bEvalRing_bShiftX, bEvalRing_bScale, bEvalRing_bShiftX,
      bEvalRing_bScale, bEvalRing_bShiftX,
      bEvalRing_bMul (WeylLoc K) (X_mul_Q K)]
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_ofNat, hDcast]
    dsimp only [E]
    rw [c1, c2, c3, c4, c5]

/-- **Main 6-Slot Projective `τ̃`-Invariance Kronecker Certificate Theorem:**
If `checkTauDataBounded D_tau tAp tAz`, `hTauWeyl`, `checkQuadOpBounded A`, and `checkTauFixes`,
then `mkTau` fixes `evalQuadOp (WeylLoc K) (weylQuad K) A` in `WeylLoc K`. -/
theorem mkTau_fixes_evalQuadOp_of_kron (K : Type*) [Field K] [CharZero K]
    (D_tau : Int) (tAp tAz : BPoly)
    (hTauBd : checkTauDataBounded D_tau tAp tAz = true)
    (hTauWeyl :
      ((mkVxPows kronBx).x2 * (evalJet2 tAz kronBx kronBq).dx -
       6 * kronBx * (evalJet2 tAz kronBx kronBq).v +
       2 * (evalJet2 tAz kronBx kronBq).dq +
       (evalJet2 tAp kronBx kronBq).dq == 0) = true)
    (A : QuadOpData)
    (hABd : checkQuadOpBounded A = true)
    (hFix :
      checkTauFixes D_tau (evalJet2 tAp kronBx kronBq) (evalJet2 tAz kronBx kronBq)
        kronBx kronBq (mkVxPows kronBx) A (evalOpJet A kronBx kronBq) = true) :
    mkTau K D_tau tAp tAz hTauBd hTauWeyl
      (evalQuadOp (WeylLoc K) (weylQuad K) A) =
      evalQuadOp (WeylLoc K) (weylQuad K) A := by
  have hd := tauDataBounded_of_bool hTauBd
  rcases tauFixPolys_eq_zero_of_kron K hTauBd hABd hFix with ⟨z20, z11, z02, z10, z01, z00⟩
  rcases cleared_tau_monomials K hd.d_ne tAp tAz with ⟨ctz, ctp, ctz2, ctptz, ctp2⟩
  let τ := mkTau K D_tau tAp tAz hTauBd hTauWeyl
  let u := tauU K D_tau
  have hDcast : (D_tau : WeylLoc K) = u := (tauU_eq_intCast K D_tau).symm
  unfold checkQuadOpBounded at hABd
  simp only [Bool.and_eq_true] at hABd
  rcases hABd with ⟨⟨⟨⟨⟨ba20, ba11⟩, ba02⟩, ba10⟩, ba01⟩, ba00⟩
  have ja20 := polyJet2Bounded_of_bool ba20
  have ja11 := polyJet2Bounded_of_bool ba11
  have ja02 := polyJet2Bounded_of_bool ba02
  have ja10 := polyJet2Bounded_of_bool ba10
  have ja01 := polyJet2Bounded_of_bool ba01
  have ja00 := polyJet2Bounded_of_bool ba00
  dsimp only [mkOpPolyJet, mkPolyJet2] at ja20 ja11 ja02 ja10 ja01 ja00
  have hτP : τ (P K) = tauImgP K D_tau tAp := mkTau_P K D_tau tAp tAz hTauBd hTauWeyl
  have hτZ : τ (Z K) = tauImgZ K D_tau tAz := mkTau_Z K D_tau tAp tAz hTauBd hTauWeyl
  have slot_proj : ∀ {f : BPoly}, bDegQLe 22 f →
      (X K) ^ 22 * τ (bEvalRing (WeylLoc K) (X K) (Q K) f) =
        bEvalRing (WeylLoc K) (X K) (Q K) (bProjT 22 f) := by
    intro f hf
    rw [algHom_bEvalRing K τ (X K) (Q K) f]
    dsimp only [τ]
    rw [mkTau_X, mkTau_Q]
    exact (bEvalRing_bProjT (WeylLoc K) (X_mul_Q K) (X_mul_XInv K) (XInv_mul_X K) hf).symm
  have pull_slot : ∀ {f : BPoly} (hf : bDegQLe 22 f) (M : WeylLoc K),
      (u * u * (X K) ^ 38) * (τ (bEvalRing (WeylLoc K) (X K) (Q K) f) * M) =
        bEvalRing (WeylLoc K) (X K) (Q K) (bProjT 22 f) * ((u * u * (X K) ^ 16) * M) := by
    intro f hf M
    have hpow : (X K) ^ 38 = (X K) ^ 16 * (X K) ^ 22 := by rw [← pow_add]
    have hcomm : (u * u * (X K) ^ 16) * bEvalRing (WeylLoc K) (X K) (Q K) (bProjT 22 f) =
        bEvalRing (WeylLoc K) (X K) (Q K) (bProjT 22 f) * (u * u * (X K) ^ 16) :=
      ((((InXQ.algMap _).mul (InXQ.algMap _)).mul (InXQ.x.pow 16)).comm (InXQ.ev _)).eq
    calc (u * u * (X K) ^ 38) * (τ (bEvalRing (WeylLoc K) (X K) (Q K) f) * M)
        = (u * u * (X K) ^ 16) * (((X K) ^ 22 * τ (bEvalRing (WeylLoc K) (X K) (Q K) f)) * M) := by
            rw [hpow]; simp only [mul_assoc]
      _ = ((u * u * (X K) ^ 16) * bEvalRing (WeylLoc K) (X K) (Q K) (bProjT 22 f)) * M := by
            rw [slot_proj hf, ← mul_assoc]
      _ = bEvalRing (WeylLoc K) (X K) (Q K) (bProjT 22 f) * ((u * u * (X K) ^ 16) * M) := by
            rw [hcomm, mul_assoc]
  have pull_slot1 : ∀ {f : BPoly} (hf : bDegQLe 22 f),
      (u * u * (X K) ^ 38) * τ (bEvalRing (WeylLoc K) (X K) (Q K) f) =
        (u * u * (X K) ^ 16) * bEvalRing (WeylLoc K) (X K) (Q K) (bProjT 22 f) := by
    intro f hf
    have hpow : (X K) ^ 38 = (X K) ^ 16 * (X K) ^ 22 := by rw [← pow_add]
    calc (u * u * (X K) ^ 38) * τ (bEvalRing (WeylLoc K) (X K) (Q K) f)
        = (u * u * (X K) ^ 16) * ((X K) ^ 22 * τ (bEvalRing (WeylLoc K) (X K) (Q K) f)) := by
            rw [hpow]; simp only [mul_assoc]
      _ = (u * u * (X K) ^ 16) * bEvalRing (WeylLoc K) (X K) (Q K) (bProjT 22 f) := by
            rw [slot_proj hf]
  let S := mkTauFixPolys D_tau tAp tAz A
  have hcleared : (u * u * (X K) ^ 38) *
      (τ (evalQuadOp (WeylLoc K) (weylQuad K) A) - evalQuadOp (WeylLoc K) (weylQuad K) A) =
      ((u * u * (X K) ^ 16) * bEvalRing (WeylLoc K) (X K) (Q K) S.s20) * (P K * P K) +
      ((u * u * (X K) ^ 14) * bEvalRing (WeylLoc K) (X K) (Q K) S.s11) * (P K * Z K) +
      ((u * u * (X K) ^ 12) * bEvalRing (WeylLoc K) (X K) (Q K) S.s02) * (Z K * Z K) +
      ((u * (X K) ^ 8) * bEvalRing (WeylLoc K) (X K) (Q K) S.s10) * P K +
      ((u * (X K) ^ 6) * bEvalRing (WeylLoc K) (X K) (Q K) S.s01) * Z K +
      bEvalRing (WeylLoc K) (X K) (Q K) S.s00 := by
    dsimp only [evalQuadOp, weylQuad]
    simp only [map_add, map_mul, hτP, hτZ]
    rw [mul_sub]
    simp only [mul_add]
    rw [pull_slot ja20.dv, pull_slot ja11.dv, pull_slot ja02.dv,
      pull_slot ja10.dv, pull_slot ja01.dv, pull_slot1 ja00.dv]
    dsimp only [u]
    rw [ctp2, ctptz, ctz2, ctp, ctz]
    let xu : xqSubring K := ⟨u, InXQ.algMap _⟩
    let xx : xqSubring K := ⟨X K, InXQ.x⟩
    let eAp : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) tAp, InXQ.ev _⟩
    let eAz : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) tAz, InXQ.ev _⟩
    let eg20 : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) (mkGamma20 D_tau tAp), InXQ.ev _⟩
    let eg11 : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) (mkGamma11 D_tau tAp tAz), InXQ.ev _⟩
    let eg02 : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) (mkGamma02 D_tau tAz), InXQ.ev _⟩
    let ea20 : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) A.a20, InXQ.ev _⟩
    let ea11 : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) A.a11, InXQ.ev _⟩
    let ea02 : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) A.a02, InXQ.ev _⟩
    let ea10 : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) A.a10, InXQ.ev _⟩
    let ea01 : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) A.a01, InXQ.ev _⟩
    let ea00 : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) A.a00, InXQ.ev _⟩
    let eta20 : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) (bProjT 22 A.a20), InXQ.ev _⟩
    let eta11 : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) (bProjT 22 A.a11), InXQ.ev _⟩
    let eta02 : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) (bProjT 22 A.a02), InXQ.ev _⟩
    let eta10 : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) (bProjT 22 A.a10), InXQ.ev _⟩
    let eta01 : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) (bProjT 22 A.a01), InXQ.ev _⟩
    let eta00 : xqSubring K := ⟨bEvalRing (WeylLoc K) (X K) (Q K) (bProjT 22 A.a00), InXQ.ev _⟩
    have coe_eq : ∀ {a b : xqSubring K}, a = b →
        (xqSubring K).subtype a = (xqSubring K).subtype b :=
      congrArg (xqSubring K).subtype
    have r20 := coe_eq (by ring :
      eta20 * (xu * xu * xx ^ 16) - (xu * xu * xx ^ 38) * ea20 =
        (xu * xu * xx ^ 16) * (eta20 - xx ^ 22 * ea20))
    have r11 := coe_eq (by ring :
      eta20 * ((xu * xu * xx ^ 14) * 4) + eta11 * ((xu * xu * xx ^ 14) * (- xx ^ 2)) -
        (xu * xu * xx ^ 38) * ea11 =
        (xu * xu * xx ^ 14) * ((4 : Int) * eta20 - xx ^ 2 * eta11 - xx ^ 24 * ea11))
    have r02 := coe_eq (by ring :
      eta20 * ((xu * xu * xx ^ 12) * 4) + eta11 * ((xu * xu * xx ^ 12) * (-(2 * xx ^ 2))) +
        eta02 * ((xu * xu * xx ^ 12) * xx ^ 4) - (xu * xu * xx ^ 38) * ea02 =
        (xu * xu * xx ^ 12) * ((4 : Int) * eta20 - (2 : Int) * (xx ^ 2 * eta11) +
          xx ^ 4 * eta02 - xx ^ 26 * ea02))
    have r10 := coe_eq (by ring :
      eta20 * ((xu * xx ^ 8) * (-(2 * eAp))) + eta11 * ((xu * xx ^ 8) * (-(xx ^ 2 * eAz))) +
        eta10 * ((xu * xx ^ 8) * (-(xu * xx ^ 8))) - (xu * xu * xx ^ 38) * ea10 =
        (xu * xx ^ 8) * (((-2 : Int) * (eAp * eta20) - xx ^ 2 * (eAz * eta11) -
          xu * (xx ^ 8 * eta10)) - xu * (xx ^ 30 * ea10)))
    have r01 := coe_eq (by ring :
      eta20 * ((xu * xx ^ 6) * (-(4 * xu * xx ^ 7) - 4 * eAp)) +
        eta11 * ((xu * xx ^ 6) * (xx ^ 2 * (eAp - 2 * eAz))) +
        eta02 * ((xu * xx ^ 6) * (2 * xx ^ 4 * eAz)) +
        eta10 * ((xu * xx ^ 6) * (-(2 * xu * xx ^ 8))) +
        eta01 * ((xu * xx ^ 6) * (xu * xx ^ 10)) - (xu * xu * xx ^ 38) * ea01 =
        (xu * xx ^ 6) * (((((xx ^ 7 * ((-4 : Int) * xu) + (-4 : Int) * eAp) * eta20 +
          xx ^ 2 * ((eAp - (2 : Int) * eAz) * eta11)) +
          (2 : Int) * (xx ^ 4 * (eAz * eta02))) -
          (2 * xu) * (xx ^ 8 * eta10) + xu * (xx ^ 10 * eta01)) - xu * (xx ^ 32 * ea01)))
    have r00 := coe_eq (by ring :
      eta20 * eg20 + eta11 * eg11 + eta02 * eg02 +
        eta10 * (xu * xx ^ 8 * eAp) + eta01 * (xu * xx ^ 10 * eAz) +
        (xu * xu * xx ^ 16) * eta00 - (xu * xu * xx ^ 38) * ea00 =
        (((((eg20 * eta20 + eg11 * eta11) + eg02 * eta02) +
          xu * (xx ^ 8 * (eAp * eta10))) + xu * (xx ^ 10 * (eAz * eta01))) +
          (xu * xu) * (xx ^ 16 * eta00)) - (xu * xu) * (xx ^ 38 * ea00))
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat,
      Subring.subtype_apply, Int.cast_neg, Int.cast_ofNat,
      xu, xx, eAp, eAz, eg20, eg11, eg02, ea20, ea11, ea02, ea10, ea01, ea00,
      eta20, eta11, eta02, eta10, eta01, eta00] at r20 r11 r02 r10 r01 r00
    dsimp only [S, mkTauFixPolys, u] at r20 r11 r02 r10 r01 r00 ⊢
    simp only [bEvalRing_bSub, bEvalRing_bAdd, bEvalRing_bScale, bEvalRing_bShiftX,
      bEvalRing_bConst, bEvalRing_bMul (WeylLoc K) (X_mul_Q K),
      Int.cast_mul, Int.cast_neg, Int.cast_ofNat, hDcast]
    dsimp only [u]
    rw [← r20, ← r11, ← r02, ← r10, ← r01, ← r00]
    simp only [mul_add, sub_mul, add_mul, ← mul_assoc _ _ (P K), ← mul_assoc _ _ (Z K)]
    abel
  rw [z20, z11, z02, z10, z01, z00] at hcleared
  simp only [mul_zero, zero_mul, add_zero] at hcleared
  have hcancel : τ (evalQuadOp (WeylLoc K) (weylQuad K) A) -
      evalQuadOp (WeylLoc K) (weylQuad K) A = 0 := by
    have hleft : ((XInv K) ^ 38 * tauUInv K D_tau * tauUInv K D_tau) *
        (u * u * (X K) ^ 38) = 1 := by
      dsimp only [u]
      calc ((XInv K) ^ 38 * tauUInv K D_tau * tauUInv K D_tau) *
              (tauU K D_tau * tauU K D_tau * (X K) ^ 38)
          = ((XInv K) ^ 38 * tauUInv K D_tau) *
              ((tauUInv K D_tau * tauU K D_tau) * tauU K D_tau) * (X K) ^ 38 := by
              simp only [mul_assoc]
        _ = (XInv K) ^ 38 * (tauUInv K D_tau * tauU K D_tau) * (X K) ^ 38 := by
              conv_lhs => rw [tauUInv_mul_tauU K hd.d_ne, one_mul, mul_assoc ((XInv K) ^ 38)]
        _ = 1 := by rw [tauUInv_mul_tauU K hd.d_ne, mul_one, XInv_pow_mul_X_pow K 38]
    calc τ (evalQuadOp (WeylLoc K) (weylQuad K) A) -
            evalQuadOp (WeylLoc K) (weylQuad K) A
        = (((XInv K) ^ 38 * tauUInv K D_tau * tauUInv K D_tau) * (u * u * (X K) ^ 38)) *
            (τ (evalQuadOp (WeylLoc K) (weylQuad K) A) -
              evalQuadOp (WeylLoc K) (weylQuad K) A) := by rw [hleft, one_mul]
      _ = ((XInv K) ^ 38 * tauUInv K D_tau * tauUInv K D_tau) *
            ((u * u * (X K) ^ 38) *
              (τ (evalQuadOp (WeylLoc K) (weylQuad K) A) -
                evalQuadOp (WeylLoc K) (weylQuad K) A)) := by rw [mul_assoc]
      _ = 0 := by rw [hcleared, mul_zero]
  exact sub_eq_zero.mp hcancel

end Involution

end WeylLoc
end Dixmier2D
