/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Specification, Axiom, and Declaration-Block Audit (`Audit.lean`)

Verifies at elaboration time that:
1. Both public theorems in `Solution.lean` depend strictly on standard Lean axioms inside
   `{propext, Classical.choice, Quot.sound}` (with zero `sorryAx`, zero `Lean.ofReduceBool` /
   `native_decide`, and zero custom axioms).
2. `Challenge.lean` and `Solution.lean` share identical public definition blocks for
   `WeylAlgebra.Rel`, `WeylAlgebra`, `WeylAlgebra.mkAlgHom`, `WeylAlgebra.of`, and
   `Arxiv.«math.0608009».DixmierConjectureFor`.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``Arxiv.«math.0608009».dixmier_conjecture.variants.dimension_two,
    ``Arxiv.«math.0608009».dixmier_conjecture.variants.dimension_two_non_surjective
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let startMarker := "namespace WeylAlgebra"
  let defMarker := "def DixmierConjectureFor (n : ℕ) : Prop :=\n  ∀ φ : WeylAlgebra K (Fin n) →ₐ[K] WeylAlgebra K (Fin n), Function.Bijective φ"
  match chalSrc.splitOn startMarker, solSrc.splitOn startMarker with
  | _ :: cRest, _ :: sRest =>
    let cBody := String.intercalate startMarker cRest
    let sBody := String.intercalate startMarker sRest
    match cBody.splitOn defMarker with
    | prefixPart :: _ =>
      if !(sBody.startsWith (prefixPart ++ defMarker)) then
        throwError "Solution.lean definition block diverges from frozen Challenge.lean prefix!"
    | [] => throwError "Definition marker missing in Challenge.lean"
  | _, _ => throwError "Missing `namespace WeylAlgebra` block"

#check @Arxiv.«math.0608009».dixmier_conjecture.variants.dimension_two
#check @Arxiv.«math.0608009».dixmier_conjecture.variants.dimension_two_non_surjective
