/-
Copyright 2026 The Formal Conjectures Authors (original `WeylAlgebra` and `DixmierConjecture`
definitions); 2026 Tyler Wildberger (stock-Mathlib challenge boundary for the disproof of DC_2).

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

/-!
# Two-Dimensional Dixmier Conjecture Disproof — Challenge Specification (`Challenge.lean`)

Unconditional stock-Mathlib challenge matching Google DeepMind's
`FormalConjecturesForMathlib/Algebra/WeylAlgebra.lean` and
`FormalConjectures/Arxiv/math.0608009/DixmierConjecture.lean` verbatim for `WeylAlgebra.Rel`,
`WeylAlgebra`, `WeylAlgebra.mkAlgHom`, `WeylAlgebra.of`, and
`DixmierConjecture.DixmierConjectureFor` (unescaped namespace matching
`FormalConjectures/Arxiv/math.0608009/DixmierConjecture.lean` for Palomar `leanexport` compatibility), discharging the disproof of the two-dimensional
Dixmier conjecture $DC_2(K)$ over every field $K$ of characteristic zero (first proved by
Daniil Kiselev, Dec 2026, and via a minimal quadratic-momentum pure-$\mathbb{Q}$ endomorphism
and localized order-$2$ involution by Samuil Petkov, Dec 2026, Hexagon `2612.01605v1`).

In `comparator.json`, `definition_names` is omitted so all definitions above are compared by full
definitional equality, and only the target theorems below are listed under `theorem_names`.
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

namespace DixmierConjecture

variable {K : Type*} [Field K] [CharZero K]

variable (K) in
/-- The Dixmier Conjecture in dimension `n` ($DC_n$): every endomorphism of the `n`-th
Weyl algebra over `K` (a field of characteristic zero) is an automorphism. An algebra
endomorphism is an automorphism iff it is bijective. -/
def DixmierConjectureFor (n : ℕ) : Prop :=
  ∀ φ : WeylAlgebra K (Fin n) →ₐ[K] WeylAlgebra K (Fin n), Function.Bijective φ

/-- Disproof of the Dixmier Conjecture in dimension $2$ ($DC_2$) over every field `K` of
characteristic zero (`FormalConjectures/Arxiv/math.0608009/DixmierConjecture.lean`). -/
theorem dixmier_conjecture.variants.dimension_two : ¬ DixmierConjectureFor K 2 := by
  sorry

/-- Explicit non-surjective endomorphism witness in dimension $2$: over every characteristic-zero
field `K`, there exists a `K`-algebra endomorphism `φ` of `WeylAlgebra K (Fin 2)` whose range
strictly omits the first canonical position generator `WeylAlgebra.of K (Sum.inl 0)`. -/
theorem dixmier_conjecture.variants.dimension_two_non_surjective :
    ∃ φ : WeylAlgebra K (Fin 2) →ₐ[K] WeylAlgebra K (Fin 2),
      WeylAlgebra.of K (Sum.inl 0) ∉ Set.range φ := by
  sorry

end DixmierConjecture
