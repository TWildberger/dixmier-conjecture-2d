/-
Copyright 2026 The Formal Conjectures Authors (original `WeylAlgebra` and `DixmierConjecture`
definitions); 2026 Tyler Wildberger (stock-Mathlib disproof discharging `Challenge.lean`).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Fin.Basic
import Dixmier2D.Disproof

/-!
# Two-Dimensional Dixmier Conjecture Disproof — Solution (`Solution.lean`)

The public definitions (`WeylAlgebra.Rel`, `WeylAlgebra`, `WeylAlgebra.mkAlgHom`, `WeylAlgebra.of`,
`Arxiv.«math.0608009».DixmierConjectureFor`) and theorem statements below match `Challenge.lean`
and Google DeepMind's `FormalConjecturesForMathlib/Algebra/WeylAlgebra.lean` and
`FormalConjectures/Arxiv/math.0608009/DixmierConjecture.lean` verbatim, and are discharged
unconditionally over every field `K` of characteristic zero via `Dixmier2D.Disproof` (formalizing
the minimal quadratic-momentum pure-$\mathbb{Q}$ endomorphism and localized order-$2$ involution
of Samuil Petkov, Dec 2026, Hexagon `2612.01605v1`, following Daniil Kiselev's Dec 2026 first
disproof of $DC_2$).
-/

@[expose] public section

namespace WeylAlgebra

variable (R : Type*) [CommRing R] (σ : Type*)

/-- The canonical commutation relations presenting the Weyl algebra as a quotient of the
free algebra on `σ ⊕ σ`: the `Sum.inl` generators pairwise commute, the `Sum.inr`
generators pairwise commute, and the commutator of the `i`-th `Sum.inl` generator with the
`j`-th `Sum.inr` generator is `δ i j`. -/
inductive Rel : FreeAlgebra R (σ ⊕ σ) → FreeAlgebra R (σ ⊕ σ) → Prop
  | inl_mul_comm (i j : σ) :
      Rel (FreeAlgebra.ι R (Sum.inl i) * FreeAlgebra.ι R (Sum.inl j))
        (FreeAlgebra.ι R (Sum.inl j) * FreeAlgebra.ι R (Sum.inl i))
  | inr_mul_comm (i j : σ) :
      Rel (FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inr j))
        (FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inr i))
  | inl_mul_inr_of_ne {i j : σ} (h : i ≠ j) :
      Rel (FreeAlgebra.ι R (Sum.inl i) * FreeAlgebra.ι R (Sum.inr j))
        (FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inl i))
  | inl_mul_inr_self (i : σ) :
      Rel (FreeAlgebra.ι R (Sum.inl i) * FreeAlgebra.ι R (Sum.inr i))
        (FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inl i) + 1)

end WeylAlgebra

/-- The Weyl algebra over `R` on the index type `σ`: the free `R`-algebra on `σ ⊕ σ`
modulo the canonical commutation relations `WeylAlgebra.Rel`. For `σ = Fin n` this is the
`n`-th Weyl algebra $A_n(R)$. -/
def WeylAlgebra (R : Type*) [CommRing R] (σ : Type*) : Type _ :=
  RingQuot (WeylAlgebra.Rel R σ)

namespace WeylAlgebra

variable (R : Type*) [CommRing R] (σ : Type*)

instance : Ring (WeylAlgebra R σ) :=
  inferInstanceAs (Ring (RingQuot (Rel R σ)))

instance : Algebra R (WeylAlgebra R σ) :=
  inferInstanceAs (Algebra R (RingQuot (Rel R σ)))

instance : Inhabited (WeylAlgebra R σ) := ⟨0⟩

/-- The quotient map from the free algebra on `σ ⊕ σ` onto the Weyl algebra. -/
noncomputable def mkAlgHom : FreeAlgebra R (σ ⊕ σ) →ₐ[R] WeylAlgebra R σ :=
  RingQuot.mkAlgHom R (Rel R σ)

variable {σ}

/-- The canonical generators of the Weyl algebra: `of R (Sum.inl i)` is the `i`-th
"position" generator ($Y_i$) and `of R (Sum.inr i)` the `i`-th "momentum" generator
($Y_{i+n}$). -/
noncomputable def of (v : σ ⊕ σ) : WeylAlgebra R σ :=
  mkAlgHom R σ (FreeAlgebra.ι R v)

end WeylAlgebra

namespace Arxiv.«math.0608009»

variable {K : Type*} [Field K] [CharZero K]

variable (K) in
/-- The Dixmier Conjecture in dimension `n` ($DC_n$): every endomorphism of the `n`-th
Weyl algebra over `K` (a field of characteristic zero) is an automorphism. An algebra
endomorphism is an automorphism iff it is bijective. -/
def DixmierConjectureFor (n : ℕ) : Prop :=
  ∀ φ : WeylAlgebra K (Fin n) →ₐ[K] WeylAlgebra K (Fin n), Function.Bijective φ

private noncomputable def weyl2Quad (L : Type*) [Field L] :
    Dixmier2D.WeylQuadruple (WeylAlgebra L (Fin 2)) where
  X := WeylAlgebra.of L (Sum.inl 0)
  Q := WeylAlgebra.of L (Sum.inl 1)
  P := - WeylAlgebra.of L (Sum.inr 0)
  Z := - WeylAlgebra.of L (Sum.inr 1)
  hXQ := by
    change RingQuot.mkAlgHom L (WeylAlgebra.Rel L (Fin 2)) (FreeAlgebra.ι L (Sum.inl 0)) *
      RingQuot.mkAlgHom L (WeylAlgebra.Rel L (Fin 2)) (FreeAlgebra.ι L (Sum.inl 1)) = _
    rw [← map_mul, RingQuot.mkAlgHom_rel L (WeylAlgebra.Rel.inl_mul_comm 0 1), map_mul]
    rfl
  hPZ := by
    rw [neg_mul_neg, neg_mul_neg]
    change RingQuot.mkAlgHom L (WeylAlgebra.Rel L (Fin 2)) (FreeAlgebra.ι L (Sum.inr 0)) *
      RingQuot.mkAlgHom L (WeylAlgebra.Rel L (Fin 2)) (FreeAlgebra.ι L (Sum.inr 1)) = _
    rw [← map_mul, RingQuot.mkAlgHom_rel L (WeylAlgebra.Rel.inr_mul_comm 0 1), map_mul]
    rfl
  hPQ := by
    rw [neg_mul, mul_neg]
    congr 1
    have hrel : WeylAlgebra.of L (Sum.inl (1 : Fin 2)) * WeylAlgebra.of L (Sum.inr (0 : Fin 2)) =
        WeylAlgebra.of L (Sum.inr (0 : Fin 2)) * WeylAlgebra.of L (Sum.inl (1 : Fin 2)) := by
      change RingQuot.mkAlgHom L (WeylAlgebra.Rel L (Fin 2)) (FreeAlgebra.ι L (Sum.inl 1)) *
        RingQuot.mkAlgHom L (WeylAlgebra.Rel L (Fin 2)) (FreeAlgebra.ι L (Sum.inr 0)) = _
      rw [← map_mul,
        RingQuot.mkAlgHom_rel L (WeylAlgebra.Rel.inl_mul_inr_of_ne (by decide : (1 : Fin 2) ≠ 0)),
        map_mul]
      rfl
    exact hrel.symm
  hZX := by
    rw [neg_mul, mul_neg]
    congr 1
    have hrel : WeylAlgebra.of L (Sum.inl (0 : Fin 2)) * WeylAlgebra.of L (Sum.inr (1 : Fin 2)) =
        WeylAlgebra.of L (Sum.inr (1 : Fin 2)) * WeylAlgebra.of L (Sum.inl (0 : Fin 2)) := by
      change RingQuot.mkAlgHom L (WeylAlgebra.Rel L (Fin 2)) (FreeAlgebra.ι L (Sum.inl 0)) *
        RingQuot.mkAlgHom L (WeylAlgebra.Rel L (Fin 2)) (FreeAlgebra.ι L (Sum.inr 1)) = _
      rw [← map_mul,
        RingQuot.mkAlgHom_rel L (WeylAlgebra.Rel.inl_mul_inr_of_ne (by decide : (0 : Fin 2) ≠ 1)),
        map_mul]
      rfl
    exact hrel.symm
  hPX := by
    rw [neg_mul, mul_neg]
    have hrel : WeylAlgebra.of L (Sum.inl (0 : Fin 2)) * WeylAlgebra.of L (Sum.inr (0 : Fin 2)) =
        WeylAlgebra.of L (Sum.inr (0 : Fin 2)) * WeylAlgebra.of L (Sum.inl (0 : Fin 2)) + 1 := by
      change RingQuot.mkAlgHom L (WeylAlgebra.Rel L (Fin 2)) (FreeAlgebra.ι L (Sum.inl 0)) *
        RingQuot.mkAlgHom L (WeylAlgebra.Rel L (Fin 2)) (FreeAlgebra.ι L (Sum.inr 0)) = _
      rw [← map_mul, RingQuot.mkAlgHom_rel L (WeylAlgebra.Rel.inl_mul_inr_self 0),
        map_add, map_mul, map_one]
      rfl
    rw [hrel]
    abel
  hZQ := by
    rw [neg_mul, mul_neg]
    have hrel : WeylAlgebra.of L (Sum.inl (1 : Fin 2)) * WeylAlgebra.of L (Sum.inr (1 : Fin 2)) =
        WeylAlgebra.of L (Sum.inr (1 : Fin 2)) * WeylAlgebra.of L (Sum.inl (1 : Fin 2)) + 1 := by
      change RingQuot.mkAlgHom L (WeylAlgebra.Rel L (Fin 2)) (FreeAlgebra.ι L (Sum.inl 1)) *
        RingQuot.mkAlgHom L (WeylAlgebra.Rel L (Fin 2)) (FreeAlgebra.ι L (Sum.inr 1)) = _
      rw [← map_mul, RingQuot.mkAlgHom_rel L (WeylAlgebra.Rel.inl_mul_inr_self 1),
        map_add, map_mul, map_one]
      rfl
    rw [hrel]
    abel

private def weyl2GenMap {B : Type*} (x0 x1 y0 y1 : B) : Fin 2 ⊕ Fin 2 → B
  | Sum.inl ⟨0, _⟩ => x0
  | Sum.inl ⟨_ + 1, _⟩ => x1
  | Sum.inr ⟨0, _⟩ => y0
  | Sum.inr ⟨_ + 1, _⟩ => y1

private noncomputable def weyl2Lift (L : Type*) [Field L] {B : Type*} [Ring B] [Algebra L B]
    (x0 x1 y0 y1 : B)
    (hx : x0 * x1 = x1 * x0) (hy : y0 * y1 = y1 * y0)
    (hx0y1 : x0 * y1 = y1 * x0) (hx1y0 : x1 * y0 = y0 * x1)
    (hx0y0 : x0 * y0 = y0 * x0 + 1) (hx1y1 : x1 * y1 = y1 * x1 + 1) :
    WeylAlgebra L (Fin 2) →ₐ[L] B := by
  let ψ : FreeAlgebra L (Fin 2 ⊕ Fin 2) →ₐ[L] B :=
    FreeAlgebra.lift L (weyl2GenMap x0 x1 y0 y1)
  refine RingQuot.liftAlgHom L ⟨ψ, ?_⟩
  intro a b hrel
  cases hrel with
  | inl_mul_comm i j =>
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => simp [ψ, weyl2GenMap]
      | ⟨0, _⟩, ⟨1, _⟩ => simp [ψ, weyl2GenMap, hx]
      | ⟨1, _⟩, ⟨0, _⟩ => simp [ψ, weyl2GenMap, hx]
      | ⟨1, _⟩, ⟨1, _⟩ => simp [ψ, weyl2GenMap]
  | inr_mul_comm i j =>
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => simp [ψ, weyl2GenMap]
      | ⟨0, _⟩, ⟨1, _⟩ => simp [ψ, weyl2GenMap, hy]
      | ⟨1, _⟩, ⟨0, _⟩ => simp [ψ, weyl2GenMap, hy]
      | ⟨1, _⟩, ⟨1, _⟩ => simp [ψ, weyl2GenMap]
  | inl_mul_inr_of_ne hne =>
      rename_i i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (hne rfl)
      | ⟨0, _⟩, ⟨1, _⟩ => simp [ψ, weyl2GenMap, hx0y1]
      | ⟨1, _⟩, ⟨0, _⟩ => simp [ψ, weyl2GenMap, hx1y0]
      | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (hne rfl)
  | inl_mul_inr_self i =>
      match i with
      | ⟨0, _⟩ => simp [ψ, weyl2GenMap, hx0y0]
      | ⟨1, _⟩ => simp [ψ, weyl2GenMap, hx1y1]

private theorem weyl2Lift_of (L : Type*) [Field L] {B : Type*} [Ring B] [Algebra L B]
    (x0 x1 y0 y1 : B)
    (hx : x0 * x1 = x1 * x0) (hy : y0 * y1 = y1 * y0)
    (hx0y1 : x0 * y1 = y1 * x0) (hx1y0 : x1 * y0 = y0 * x1)
    (hx0y0 : x0 * y0 = y0 * x0 + 1) (hx1y1 : x1 * y1 = y1 * x1 + 1)
    (v : Fin 2 ⊕ Fin 2) :
    weyl2Lift L x0 x1 y0 y1 hx hy hx0y1 hx1y0 hx0y0 hx1y1 (WeylAlgebra.of L v) =
      weyl2GenMap x0 x1 y0 y1 v := by
  change RingQuot.liftAlgHom L _
    (RingQuot.mkAlgHom L (WeylAlgebra.Rel L (Fin 2)) (FreeAlgebra.ι L v)) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply (weyl2GenMap x0 x1 y0 y1) v

private theorem weyl2AlgHom_ext (L : Type*) [Field L] {B : Type*} [Ring B] [Algebra L B]
    {f g : WeylAlgebra L (Fin 2) →ₐ[L] B}
    (h0 : f (WeylAlgebra.of L (Sum.inl 0)) = g (WeylAlgebra.of L (Sum.inl 0)))
    (h1 : f (WeylAlgebra.of L (Sum.inl 1)) = g (WeylAlgebra.of L (Sum.inl 1)))
    (h2 : f (WeylAlgebra.of L (Sum.inr 0)) = g (WeylAlgebra.of L (Sum.inr 0)))
    (h3 : f (WeylAlgebra.of L (Sum.inr 1)) = g (WeylAlgebra.of L (Sum.inr 1))) :
    f = g := by
  have hmk : f.comp (WeylAlgebra.mkAlgHom L (Fin 2)) =
      g.comp (WeylAlgebra.mkAlgHom L (Fin 2)) := by
    apply FreeAlgebra.hom_ext
    funext v
    match v with
    | Sum.inl ⟨0, _⟩ => exact h0
    | Sum.inl ⟨1, _⟩ => exact h1
    | Sum.inr ⟨0, _⟩ => exact h2
    | Sum.inr ⟨1, _⟩ => exact h3
  ext x
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective L (WeylAlgebra.Rel L (Fin 2)) x
  exact AlgHom.congr_fun hmk a

private noncomputable def toWeylLoc (L : Type*) [Field L] :
    WeylAlgebra L (Fin 2) →ₐ[L] Dixmier2D.WeylLoc L :=
  weyl2Lift L
    (Dixmier2D.WeylLoc.X L) (Dixmier2D.WeylLoc.Q L)
    (- Dixmier2D.WeylLoc.P L) (- Dixmier2D.WeylLoc.Z L)
    (Dixmier2D.WeylLoc.X_mul_Q L)
    (by rw [neg_mul_neg, neg_mul_neg, Dixmier2D.WeylLoc.P_mul_Z L])
    (by rw [mul_neg, neg_mul, Dixmier2D.WeylLoc.Z_mul_X L])
    (by rw [mul_neg, neg_mul, Dixmier2D.WeylLoc.P_mul_Q L])
    (by rw [mul_neg, neg_mul, Dixmier2D.WeylLoc.P_mul_X L]; abel)
    (by rw [mul_neg, neg_mul, Dixmier2D.WeylLoc.Z_mul_Q L]; abel)

private noncomputable def counterexampleEndo (L : Type*) [Field L] [CharZero L] :
    WeylAlgebra L (Fin 2) →ₐ[L] WeylAlgebra L (Fin 2) :=
  let w := weyl2Quad L
  let h := Dixmier2D.hat_weyl_relations L w
  weyl2Lift L
    (Dixmier2D.hatX L w) (Dixmier2D.hatQ L w)
    (Dixmier2D.hatY0 L w) (Dixmier2D.hatY1 L w)
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

private theorem counterexampleEndo_omits_inl0 (L : Type*) [Field L] [CharZero L] :
    WeylAlgebra.of L (Sum.inl 0) ∉ Set.range (counterexampleEndo L) := by
  let w := weyl2Quad L
  let ι := toWeylLoc L
  let φ := counterexampleEndo L
  let τ := Dixmier2D.witnessTau L
  have hιX : ι w.X = Dixmier2D.WeylLoc.X L := by
    dsimp [ι, toWeylLoc, w, weyl2Quad]
    exact weyl2Lift_of L _ _ _ _ _ _ _ _ _ _ (Sum.inl 0)
  have hιQ : ι w.Q = Dixmier2D.WeylLoc.Q L := by
    dsimp [ι, toWeylLoc, w, weyl2Quad]
    exact weyl2Lift_of L _ _ _ _ _ _ _ _ _ _ (Sum.inl 1)
  have hιP : ι w.P = Dixmier2D.WeylLoc.P L := by
    dsimp [ι, toWeylLoc, w, weyl2Quad]
    rw [map_neg, weyl2Lift_of L _ _ _ _ _ _ _ _ _ _ (Sum.inr 0)]
    simp [weyl2GenMap]
  have hιZ : ι w.Z = Dixmier2D.WeylLoc.Z L := by
    dsimp [ι, toWeylLoc, w, weyl2Quad]
    rw [map_neg, weyl2Lift_of L _ _ _ _ _ _ _ _ _ _ (Sum.inr 1)]
    simp [weyl2GenMap]
  rcases Dixmier2D.witnessTau_fixes_hats L w ι hιX hιQ hιP hιZ with ⟨f0, f1, f2, f3⟩
  have hcomp : τ.comp (ι.comp φ) = ι.comp φ := by
    apply weyl2AlgHom_ext L
    · change τ (ι (φ (WeylAlgebra.of L (Sum.inl 0)))) = ι (φ (WeylAlgebra.of L (Sum.inl 0)))
      have hφ : φ (WeylAlgebra.of L (Sum.inl 0)) = Dixmier2D.hatX L w := by
        dsimp [φ, counterexampleEndo]
        exact weyl2Lift_of L _ _ _ _ _ _ _ _ _ _ (Sum.inl 0)
      rw [hφ]; exact f0
    · change τ (ι (φ (WeylAlgebra.of L (Sum.inl 1)))) = ι (φ (WeylAlgebra.of L (Sum.inl 1)))
      have hφ : φ (WeylAlgebra.of L (Sum.inl 1)) = Dixmier2D.hatQ L w := by
        dsimp [φ, counterexampleEndo]
        exact weyl2Lift_of L _ _ _ _ _ _ _ _ _ _ (Sum.inl 1)
      rw [hφ]; exact f1
    · change τ (ι (φ (WeylAlgebra.of L (Sum.inr 0)))) = ι (φ (WeylAlgebra.of L (Sum.inr 0)))
      have hφ : φ (WeylAlgebra.of L (Sum.inr 0)) = Dixmier2D.hatY0 L w := by
        dsimp [φ, counterexampleEndo]
        exact weyl2Lift_of L _ _ _ _ _ _ _ _ _ _ (Sum.inr 0)
      rw [hφ]; exact f2
    · change τ (ι (φ (WeylAlgebra.of L (Sum.inr 1)))) = ι (φ (WeylAlgebra.of L (Sum.inr 1)))
      have hφ : φ (WeylAlgebra.of L (Sum.inr 1)) = Dixmier2D.hatY1 L w := by
        dsimp [φ, counterexampleEndo]
        exact weyl2Lift_of L _ _ _ _ _ _ _ _ _ _ (Sum.inr 1)
      rw [hφ]; exact f3
  rintro ⟨u, hu⟩
  have h1 : (ι.comp φ) u = Dixmier2D.WeylLoc.X L := by
    change ι (φ u) = Dixmier2D.WeylLoc.X L
    rw [hu]
    exact hιX
  have h2 : τ ((ι.comp φ) u) = (ι.comp φ) u :=
    AlgHom.congr_fun hcomp u
  rw [h1, Dixmier2D.witnessTau_X L] at h2
  have hzero : Dixmier2D.WeylLoc.X L + Dixmier2D.WeylLoc.X L = 0 := by
    calc Dixmier2D.WeylLoc.X L + Dixmier2D.WeylLoc.X L
        = (- Dixmier2D.WeylLoc.X L) + Dixmier2D.WeylLoc.X L :=
            congrArg (· + Dixmier2D.WeylLoc.X L) h2.symm
      _ = 0 := neg_add_cancel _
  exact Dixmier2D.WeylLoc.X_add_X_ne_zero L hzero

/-- Disproof of the Dixmier Conjecture in dimension $2$ ($DC_2$) over every field `K` of
characteristic zero (`FormalConjectures/Arxiv/math.0608009/DixmierConjecture.lean`). -/
theorem dixmier_conjecture.variants.dimension_two : ¬ DixmierConjectureFor K 2 := by
  intro hDC
  have hbij := hDC (counterexampleEndo K)
  obtain ⟨u, hu⟩ := hbij.2 (WeylAlgebra.of K (Sum.inl 0))
  exact counterexampleEndo_omits_inl0 K ⟨u, hu⟩

/-- Explicit non-surjective endomorphism witness in dimension $2$: over every characteristic-zero
field `K`, there exists a `K`-algebra endomorphism `φ` of `WeylAlgebra K (Fin 2)` whose range
strictly omits the first canonical position generator `WeylAlgebra.of K (Sum.inl 0)`. -/
theorem dixmier_conjecture.variants.dimension_two_non_surjective :
    ∃ φ : WeylAlgebra K (Fin 2) →ₐ[K] WeylAlgebra K (Fin 2),
      WeylAlgebra.of K (Sum.inl 0) ∉ Set.range φ :=
  ⟨counterexampleEndo K, counterexampleEndo_omits_inl0 K⟩

end Arxiv.«math.0608009»
