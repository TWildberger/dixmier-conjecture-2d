# Disproof of the Two-Dimensional Dixmier Conjecture ($DC_2$) in Lean 4.36.0

Clean-room Lean `v4.36.0` stock-Mathlib formalization refuting Jacques Dixmier's 1968 conjecture in dimension $2$ ($DC_2$), matching Google DeepMind's [`FormalConjecturesForMathlib/Algebra/WeylAlgebra.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Algebra/WeylAlgebra.lean) and [`FormalConjectures/Arxiv/math.0608009/DixmierConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/math.0608009/DixmierConjecture.lean) verbatim and proving:

```lean
namespace DixmierConjecture

variable {K : Type*} [Field K] [CharZero K]

variable (K) in
def DixmierConjectureFor (n : ℕ) : Prop :=
  ∀ φ : WeylAlgebra K (Fin n) →ₐ[K] WeylAlgebra K (Fin n), Function.Bijective φ

theorem dixmier_conjecture.variants.dimension_two : ¬ DixmierConjectureFor K 2

theorem dixmier_conjecture.variants.dimension_two_non_surjective :
    ∃ φ : WeylAlgebra K (Fin 2) →ₐ[K] WeylAlgebra K (Fin 2),
      WeylAlgebra.of K (Sum.inl 0) ∉ Set.range φ

end DixmierConjecture
```

over **every** field $K$ of characteristic zero (`ℚ`, `ℝ`, `ℂ`, or arbitrary `[Field K] [CharZero K]`), with **zero `sorry`**, **zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only), and **zero `native_decide`** (`Lean.ofReduceBool` absent).

---

## Mathematical Attribution

- **Daniil Kiselev (December 2026):** *Counterexamples to the Two-Dimensional Dixmier Conjecture and the Three-Dimensional Jacobian Conjecture*, Zenodo [`10.5281/zenodo.24897505`](https://doi.org/10.5281/zenodo.24897505) — first disproof of $DC_2$.
- **Samuil Petkov (December 2026):** *A Short Proof of the Failure of the Two-Dimensional Dixmier Conjecture*, Hexagon [`2612.01605v1`](https://hexagonmath.org/2612.01605v1) (CC-BY-4.0) — minimal quadratic-momentum pure-$\mathbb{Q}$ endomorphism $\varphi : A_2(K) \to A_2(K)$ and single-variable localized order-$2$ involution $\tilde{\tau} : A_2(K)[x^{-1}] \to A_2(K)[x^{-1}]$ fixing $\operatorname{im}(\varphi)$ while sending $x \mapsto -x$.
- **The Formal Conjectures Authors (2026):** [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (Apache-2.0) — `RingQuot` presentation of `WeylAlgebra` and `DixmierConjectureFor` (unescaped namespace `DixmierConjecture` from `Arxiv.«math.0608009»` for Palomar `leanexport` target-name compatibility).

---

## Architecture & Proof Hygiene

1. **`Dixmier2D/Kronecker.lean` — Structurally Recursive Bivariate Kronecker Unicity:**
   Defines dense polynomials `BPoly = List (List Int)` over $\mathbb{Z}[x, q]$, their evaluation `bEvalRing R x q` into any associative ring $R$ with $x q = q x$, formal partial derivatives $\partial_x, \partial_q$, projective shift $(T_N f)(x, q) = x^N f(-x, q + 2 x^{-1})$, submultiplicative $\ell_1$ and $q$-degree bounds, and **Bivariate Kronecker Unicity** (`bEvalRing_eq_zero_of_kron`: if $\deg_q(P) \le D_q$, $\|P\|_1 < M$, and $P((2M)^{D_q+1}, 2M) = 0$ in $\mathbb{Z}$, then every coefficient of $P$ vanishes). Uses structurally recursive `intPowNat` so all certificates reduce via pure kernel `rfl` without `native_decide`.
2. **`Dixmier2D/WeylQuad.lean` — 10-Slot Quadratic-Momentum Weyl Commutator Engine:**
   Proves the Leibniz commutator formulas $[P, f(X, Q)] = (\partial_x f)(X, Q)$ and $[Z, f(X, Q)] = (\partial_q f)(X, Q)$ in any ring $W$ equipped with a canonical `WeylQuadruple`, derives the exact 10-slot normal-ordered commutator formula for two quadratic-momentum operators ($P^3, P^2 Z, P Z^2, Z^3, P^2, P Z, Z^2, P, Z, 1$), and proves `evalQuadOp_comm_eq_of_kron` at global Kronecker point $(B_x, B_q) = (2^{47047}, 2^{1001})$ ($M = 2^{1000}, D_q = 46$).
3. **`Dixmier2D/LocalizedInvolution.lean` — Localized Algebra $A_2(K)[x^{-1}]$, Non-Triviality Representation, and $\tilde{\tau}$-Invariance:**
   Constructs `WeylLoc K = RingQuot (LocRel K)` presenting $A_2(K)[x^{-1}]$, proves **`WeylLoc.X_add_X_ne_zero`** ($X + X \ne 0$ over any `[Field K] [CharZero K]`) via an explicit faithful $K$-linear representation on `ℤ × ℕ → K` (ruling out quotient collapse), lifts the localized endomorphism `mkTau : WeylLoc K →ₐ[K] WeylLoc K` sending $(X, Q, P, Z) \mapsto (-X, Q + 2 X^{-1}, -P - 2 X^{-2} Z + D_\tau^{-1} X^{-8} A_p, Z + D_\tau^{-1} X^{-6} A_z)$, and proves the 6-slot projective invariance bridge `mkTau_fixes_evalQuadOp_of_kron`.
4. **`Dixmier2D/WitnessData.lean` & `Dixmier2D/Disproof.lean` — Pure-Kernel `rfl` Witness Certificates:**
   Embeds the cleared integer tables of the 2,032-term pure-$\mathbb{Q}$ witness (`D_X, D_Q, D_P, D_Z, D_tau, opX, opQ, opP, opZ, tAp, tAz`) and discharges `witnessBounds_ok` and `witnessKron_ok` via pure kernel `rfl`.
5. **`Challenge.lean`, `Solution.lean`, & `Audit.lean` — Verbatim FormalConjectures Interface & Axiom Audit:**
   Lifts $\varphi : \text{WeylAlgebra } K (\text{Fin } 2) \to_{\text{Alg}_K} \text{WeylAlgebra } K (\text{Fin } 2)$ and $\iota : \text{WeylAlgebra } K (\text{Fin } 2) \to_{\text{Alg}_K} \text{WeylLoc } K$, establishes $\tilde{\tau} \circ \iota \circ \varphi = \iota \circ \varphi$ on all of $A_2(K)$ by generator extensionality, and deduces `WeylAlgebra.of K (Sum.inl 0) ∉ Set.range φ` from $\tilde{\tau}(X) = -X$ and $X + X \ne 0$. `comparator.json` omits `definition_names` so all challenge definitions are checked by full definitional equality.

---

## Verification

```bash
ruby scripts/validate-formalization.rb
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
lake env leanchecker --fresh Solution
bash ./scripts/verify-comparator.sh
lake comparator --paranoid
```

## License

Apache License 2.0 (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).
