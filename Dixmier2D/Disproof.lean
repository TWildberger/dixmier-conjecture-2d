/-
Copyright 2026 Tyler Wildberger.
Algebra-agnostic assembly of the 2,032-term pure-ℚ quadratic-momentum DC_2 counterexample
endomorphism and its `τ̃`-invariance obstruction over every field `K` of characteristic zero.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Dixmier2D.WitnessData

@[expose] public section

namespace Dixmier2D

/-! ## 1. Unpacking the Pure-Kernel Kronecker Certificates -/

theorem witness_bounds_unpacked :
    D_X ≠ 0 ∧ D_Q ≠ 0 ∧ D_P ≠ 0 ∧ D_Z ≠ 0 ∧
    ((D_P * D_X).natAbs : Int) ≤ kronBoundTarget ∧
    ((D_Z * D_Q).natAbs : Int) ≤ kronBoundTarget ∧
    checkQuadOpBounded opX = true ∧ checkQuadOpBounded opQ = true ∧
    checkQuadOpBounded opP = true ∧ checkQuadOpBounded opZ = true ∧
    WeylLoc.checkTauDataBounded D_tau tAp tAz = true := by
  have h := witnessBounds_ok
  unfold witnessBoundsCheck at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3,
    of_decide_eq_true h4, of_decide_eq_true h5, of_decide_eq_true h6,
    h7, h8, h9, h10, h11⟩

theorem witness_kron_unpacked :
    checkCommJet (evalOpJet opP kronBx kronBq) (evalOpJet opX kronBx kronBq) (D_P * D_X) = true ∧
    checkCommJet (evalOpJet opZ kronBx kronBq) (evalOpJet opQ kronBx kronBq) (D_Z * D_Q) = true ∧
    checkCommJet (evalOpJet opX kronBx kronBq) (evalOpJet opQ kronBx kronBq) 0 = true ∧
    checkCommJet (evalOpJet opP kronBx kronBq) (evalOpJet opZ kronBx kronBq) 0 = true ∧
    checkCommJet (evalOpJet opZ kronBx kronBq) (evalOpJet opX kronBx kronBq) 0 = true ∧
    checkCommJet (evalOpJet opP kronBx kronBq) (evalOpJet opQ kronBx kronBq) 0 = true ∧
    ((WeylLoc.mkVxPows kronBx).x2 * (evalJet2 tAz kronBx kronBq).dx -
      6 * kronBx * (evalJet2 tAz kronBx kronBq).v +
      2 * (evalJet2 tAz kronBx kronBq).dq +
      (evalJet2 tAp kronBx kronBq).dq == 0) = true ∧
    WeylLoc.checkTauFixes D_tau (evalJet2 tAp kronBx kronBq) (evalJet2 tAz kronBx kronBq)
      kronBx kronBq (WeylLoc.mkVxPows kronBx) opX (evalOpJet opX kronBx kronBq) = true ∧
    WeylLoc.checkTauFixes D_tau (evalJet2 tAp kronBx kronBq) (evalJet2 tAz kronBx kronBq)
      kronBx kronBq (WeylLoc.mkVxPows kronBx) opQ (evalOpJet opQ kronBx kronBq) = true ∧
    WeylLoc.checkTauFixes D_tau (evalJet2 tAp kronBx kronBq) (evalJet2 tAz kronBx kronBq)
      kronBx kronBq (WeylLoc.mkVxPows kronBx) opP (evalOpJet opP kronBx kronBq) = true ∧
    WeylLoc.checkTauFixes D_tau (evalJet2 tAp kronBx kronBq) (evalJet2 tAz kronBx kronBq)
      kronBx kronBq (WeylLoc.mkVxPows kronBx) opZ (evalOpJet opZ kronBx kronBq) = true := by
  have h := witnessKron_ok
  unfold witnessKronCheck at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, cw⟩, fX⟩, fQ⟩, fP⟩, fZ⟩
  exact ⟨c1, c2, c3, c4, c5, c6, cw, fX, fQ, fP, fZ⟩

/-! ## 2. Scaled Endomorphism Generators `(hatX, hatQ, hatY0, hatY1)` in Any Weyl `K`-Algebra -/

section GenericWeyl

variable (K : Type*) [Field K] [CharZero K]
variable {W : Type*} [Ring W] [Algebra K W]

def hatX (w : WeylQuadruple W) : W :=
  algebraMap K W ((D_X : K)⁻¹) * evalQuadOp W w opX

def hatQ (w : WeylQuadruple W) : W :=
  algebraMap K W ((D_Q : K)⁻¹) * evalQuadOp W w opQ

def hatY0 (w : WeylQuadruple W) : W :=
  -(algebraMap K W ((D_P : K)⁻¹) * evalQuadOp W w opP)

def hatY1 (w : WeylQuadruple W) : W :=
  -(algebraMap K W ((D_Z : K)⁻¹) * evalQuadOp W w opZ)

omit [CharZero K] in
private theorem scaled_comm_eq (cA cB : K) (a b : W) (target : Int)
    (hab : a * b - b * a = (target : W)) :
    (algebraMap K W cA * a) * (algebraMap K W cB * b) -
      (algebraMap K W cB * b) * (algebraMap K W cA * a) =
      algebraMap K W (cA * cB * (target : K)) := by
  have hcB : a * algebraMap K W cB = algebraMap K W cB * a := (Algebra.commutes cB a).symm
  have hcA : b * algebraMap K W cA = algebraMap K W cA * b := (Algebra.commutes cA b).symm
  have h1 : (algebraMap K W cA * a) * (algebraMap K W cB * b) =
      (algebraMap K W cA * algebraMap K W cB) * (a * b) := by
    calc (algebraMap K W cA * a) * (algebraMap K W cB * b)
        = algebraMap K W cA * (a * algebraMap K W cB) * b := by simp only [mul_assoc]
      _ = (algebraMap K W cA * algebraMap K W cB) * (a * b) := by
          rw [hcB]; simp only [mul_assoc]
  have h2 : (algebraMap K W cB * b) * (algebraMap K W cA * a) =
      (algebraMap K W cA * algebraMap K W cB) * (b * a) := by
    have hcomm : algebraMap K W cB * algebraMap K W cA =
        algebraMap K W cA * algebraMap K W cB := by
      rw [← map_mul, mul_comm cB cA, map_mul]
    calc (algebraMap K W cB * b) * (algebraMap K W cA * a)
        = algebraMap K W cB * (b * algebraMap K W cA) * a := by simp only [mul_assoc]
      _ = (algebraMap K W cB * algebraMap K W cA) * (b * a) := by
          rw [hcA]; simp only [mul_assoc]
      _ = (algebraMap K W cA * algebraMap K W cB) * (b * a) := by rw [hcomm]
  rw [h1, h2, ← mul_sub, hab, ← map_mul, ← map_intCast (algebraMap K W) target, ← map_mul]

/-- The four scaled images `(hatX, hatQ, hatY0, hatY1)` satisfy all canonical 2D Weyl
relations (`[hatX, hatY0] = 1`, `[hatQ, hatY1] = 1`, and the four vanishing brackets). -/
theorem hat_weyl_relations (w : WeylQuadruple W) :
    hatX K w * hatQ K w = hatQ K w * hatX K w ∧
    hatY0 K w * hatY1 K w = hatY1 K w * hatY0 K w ∧
    hatX K w * hatY1 K w = hatY1 K w * hatX K w ∧
    hatQ K w * hatY0 K w = hatY0 K w * hatQ K w ∧
    hatX K w * hatY0 K w = hatY0 K w * hatX K w + 1 ∧
    hatQ K w * hatY1 K w = hatY1 K w * hatQ K w + 1 := by
  rcases witness_bounds_unpacked with
    ⟨hDX, hDQ, hDP, hDZ, htPX, htZQ, hbX, hbQ, hbP, hbZ, _⟩
  rcases witness_kron_unpacked with
    ⟨hkPX, hkZQ, hkXQ, hkPZ, hkZX, hkPQ, _⟩
  have h0bd : ((0 : Int).natAbs : Int) ≤ kronBoundTarget :=
    intPowNat_nonneg (intPowNat_nonneg (by decide) 48) 20
  have cPX := evalQuadOp_comm_eq_of_kron w opP opX (D_P * D_X) hbP hbX htPX hkPX
  have cZQ := evalQuadOp_comm_eq_of_kron w opZ opQ (D_Z * D_Q) hbZ hbQ htZQ hkZQ
  have cXQ := evalQuadOp_comm_eq_of_kron w opX opQ 0 hbX hbQ h0bd hkXQ
  have cPZ := evalQuadOp_comm_eq_of_kron w opP opZ 0 hbP hbZ h0bd hkPZ
  have cZX := evalQuadOp_comm_eq_of_kron w opZ opX 0 hbZ hbX h0bd hkZX
  have cPQ := evalQuadOp_comm_eq_of_kron w opP opQ 0 hbP hbQ h0bd hkPQ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [hatX, hatQ]
    have hs := scaled_comm_eq K ((D_X : K)⁻¹) ((D_Q : K)⁻¹) _ _ 0 cXQ
    simp only [Int.cast_zero, mul_zero, map_zero] at hs
    exact sub_eq_zero.mp hs
  · dsimp [hatY0, hatY1]
    rw [neg_mul_neg, neg_mul_neg]
    have hs := scaled_comm_eq K ((D_P : K)⁻¹) ((D_Z : K)⁻¹) _ _ 0 cPZ
    simp only [Int.cast_zero, mul_zero, map_zero] at hs
    exact sub_eq_zero.mp hs
  · dsimp [hatX, hatY1]
    rw [mul_neg, neg_mul]
    have hs := scaled_comm_eq K ((D_Z : K)⁻¹) ((D_X : K)⁻¹) _ _ 0 cZX
    simp only [Int.cast_zero, mul_zero, map_zero] at hs
    rw [sub_eq_zero.mp hs]
  · dsimp [hatQ, hatY0]
    rw [mul_neg, neg_mul]
    have hs := scaled_comm_eq K ((D_P : K)⁻¹) ((D_Q : K)⁻¹) _ _ 0 cPQ
    simp only [Int.cast_zero, mul_zero, map_zero] at hs
    rw [sub_eq_zero.mp hs]
  · dsimp [hatX, hatY0]
    rw [mul_neg, neg_mul]
    have hs := scaled_comm_eq K ((D_P : K)⁻¹) ((D_X : K)⁻¹) _ _ (D_P * D_X) cPX
    have hK : ((D_P : K)⁻¹) * ((D_X : K)⁻¹) * ((D_P * D_X : Int) : K) = 1 := by
      have hp0 : (D_P : K) ≠ 0 := Int.cast_ne_zero.mpr hDP
      have hx0 : (D_X : K) ≠ 0 := Int.cast_ne_zero.mpr hDX
      push_cast
      calc (D_P : K)⁻¹ * (D_X : K)⁻¹ * ((D_P : K) * (D_X : K))
          = ((D_P : K)⁻¹ * (D_P : K)) * ((D_X : K)⁻¹ * (D_X : K)) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hp0, inv_mul_cancel₀ hx0, one_mul]
    rw [hK, map_one] at hs
    rw [sub_eq_iff_eq_add.mp hs]
    abel
  · dsimp [hatQ, hatY1]
    rw [mul_neg, neg_mul]
    have hs := scaled_comm_eq K ((D_Z : K)⁻¹) ((D_Q : K)⁻¹) _ _ (D_Z * D_Q) cZQ
    have hK : ((D_Z : K)⁻¹) * ((D_Q : K)⁻¹) * ((D_Z * D_Q : Int) : K) = 1 := by
      have hz0 : (D_Z : K) ≠ 0 := Int.cast_ne_zero.mpr hDZ
      have hq0 : (D_Q : K) ≠ 0 := Int.cast_ne_zero.mpr hDQ
      push_cast
      calc (D_Z : K)⁻¹ * (D_Q : K)⁻¹ * ((D_Z : K) * (D_Q : K))
          = ((D_Z : K)⁻¹ * (D_Z : K)) * ((D_Q : K)⁻¹ * (D_Q : K)) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hz0, inv_mul_cancel₀ hq0, one_mul]
    rw [hK, map_one] at hs
    rw [sub_eq_iff_eq_add.mp hs]
    abel

/-! ## 3. Localized Involution `witnessTau` Fixing `(ι hatX, ι hatQ, ι hatY0, ι hatY1)` -/

noncomputable def witnessTau : WeylLoc K →ₐ[K] WeylLoc K :=
  WeylLoc.mkTau K D_tau tAp tAz
    witness_bounds_unpacked.2.2.2.2.2.2.2.2.2.2
    witness_kron_unpacked.2.2.2.2.2.2.1

theorem witnessTau_X : witnessTau K (WeylLoc.X K) = - WeylLoc.X K :=
  WeylLoc.mkTau_X K D_tau tAp tAz _ _

omit [CharZero K] in
private theorem map_evalQuadOp (w : WeylQuadruple W) (ι : W →ₐ[K] WeylLoc K)
    (hX : ι w.X = WeylLoc.X K) (hQ : ι w.Q = WeylLoc.Q K)
    (hP : ι w.P = WeylLoc.P K) (hZ : ι w.Z = WeylLoc.Z K)
    (A : QuadOpData) :
    ι (evalQuadOp W w A) = evalQuadOp (WeylLoc K) (WeylLoc.weylQuad K) A := by
  have hu : ∀ r : UPoly, ι (uEvalRing W w.Q r) = uEvalRing (WeylLoc K) (WeylLoc.Q K) r := by
    intro r
    induction r with
    | nil => simp [uEvalRing]
    | cons c cs ih => simp [uEvalRing, hQ, ih]
  have hb : ∀ f : BPoly,
      ι (bEvalRing W w.X w.Q f) =
        bEvalRing (WeylLoc K) (WeylLoc.X K) (WeylLoc.Q K) f := by
    intro f
    induction f with
    | nil => simp [bEvalRing]
    | cons r rs ih => simp [bEvalRing, hX, hu, ih]
  dsimp [evalQuadOp, WeylLoc.weylQuad]
  simp only [map_add, map_mul, hb, hP, hZ]

theorem witnessTau_fixes_hats (w : WeylQuadruple W) (ι : W →ₐ[K] WeylLoc K)
    (hX : ι w.X = WeylLoc.X K) (hQ : ι w.Q = WeylLoc.Q K)
    (hP : ι w.P = WeylLoc.P K) (hZ : ι w.Z = WeylLoc.Z K) :
    witnessTau K (ι (hatX K w)) = ι (hatX K w) ∧
    witnessTau K (ι (hatQ K w)) = ι (hatQ K w) ∧
    witnessTau K (ι (hatY0 K w)) = ι (hatY0 K w) ∧
    witnessTau K (ι (hatY1 K w)) = ι (hatY1 K w) := by
  rcases witness_bounds_unpacked with
    ⟨_, _, _, _, _, _, hbX, hbQ, hbP, hbZ, hTauBd⟩
  rcases witness_kron_unpacked with
    ⟨_, _, _, _, _, _, hTauWeyl, hfX, hfQ, hfP, hfZ⟩
  have fixX := WeylLoc.mkTau_fixes_evalQuadOp_of_kron K D_tau tAp tAz hTauBd hTauWeyl opX hbX hfX
  have fixQ := WeylLoc.mkTau_fixes_evalQuadOp_of_kron K D_tau tAp tAz hTauBd hTauWeyl opQ hbQ hfQ
  have fixP := WeylLoc.mkTau_fixes_evalQuadOp_of_kron K D_tau tAp tAz hTauBd hTauWeyl opP hbP hfP
  have fixZ := WeylLoc.mkTau_fixes_evalQuadOp_of_kron K D_tau tAp tAz hTauBd hTauWeyl opZ hbZ hfZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [hatX, witnessTau]
    rw [map_mul, AlgHom.commutes, map_evalQuadOp K w ι hX hQ hP hZ opX,
      map_mul, AlgHom.commutes, fixX]
  · dsimp [hatQ, witnessTau]
    rw [map_mul, AlgHom.commutes, map_evalQuadOp K w ι hX hQ hP hZ opQ,
      map_mul, AlgHom.commutes, fixQ]
  · dsimp [hatY0, witnessTau]
    rw [map_neg, map_mul, AlgHom.commutes, map_evalQuadOp K w ι hX hQ hP hZ opP,
      map_neg, map_mul, AlgHom.commutes, fixP]
  · dsimp [hatY1, witnessTau]
    rw [map_neg, map_mul, AlgHom.commutes, map_evalQuadOp K w ι hX hQ hP hZ opZ,
      map_neg, map_mul, AlgHom.commutes, fixZ]

end GenericWeyl

end Dixmier2D
