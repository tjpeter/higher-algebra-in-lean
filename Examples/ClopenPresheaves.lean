import HigherAlgebra
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Topology.Sets.Closeds

/-! The ambient presheaf category in the Stone-space application. -/

open CategoryTheory HigherAlgebra SSet TopologicalSpace
open scoped Simplicial

universe u

namespace HigherAlgebraExamples

/-- Presheaves on the poset of clopen subsets, indexed by reverse inclusion.
The construction makes sense for every topological space. -/
abbrev ClopenPresheaves (X : Type u) [TopologicalSpace X] (E : SSet.{u}) : SSet.{u} :=
  Diagram (nerve (Clopens X)ᵒᵖ) E

example (X : Type u) [TopologicalSpace X] (E : SSet.{u}) [Quasicategory E] :
    Quasicategory (ClopenPresheaves X E) := inferInstance

section

variable {X : Type u} [TopologicalSpace X] (E : SSet.{u}) (U : Clopens X)

/-- Evaluation at the vertex of the opposite clopen poset corresponding to `U`. -/
def evalClopen : ClopenPresheaves X E ⟶ E :=
  Diagram.eval E (nerveEquiv.symm (Opposite.op U))

example : Diagram.constant (nerve (Clopens X)ᵒᵖ) E ≫ evalClopen E U = 𝟙 E :=
  Diagram.constant_eval E _

/-- A presheaf represented by a simplicial map `P` evaluates to its actual value at `U`. -/
example (P : nerve (Clopens X)ᵒᵖ ⟶ E) :
    MonoidalClosed.curry (CartesianMonoidalCategory.fst _ Δ[0] ≫ P) ≫ evalClopen E U =
      SSet.const (P.app _ (nerveEquiv.symm (Opposite.op U))) :=
  Diagram.eval_vertex P _

end

/-- Given the coefficient lifting theorem of HA 1.1.1.7, any presheaf arrow
extends to one square which is a cofiber square at every clopen. -/
theorem exists_pointwise_cofiber_square (X : Type u) [TopologicalSpace X] (E : SSet.{u})
    [Quasicategory E] (hE : (MorphismProperty.monomorphisms SSet).rlp (CofiberSquare.forget E))
    (f : Δ[1] ⟶ ClopenPresheaves X E) :
    ∃ s : SquareShape ⟶ ClopenPresheaves X E, SSet.ι₀ ≫ s = f ∧
      ∀ U : Clopens X, CofiberSquare.IsCofiber (s ≫ evalClopen E U) := by
  obtain ⟨s, hs, h⟩ := CofiberSquare.exists_pointwise hE f
  exact ⟨s, hs, fun U ↦ h (nerveEquiv.symm (Opposite.op U))⟩

/-- If the pointed span is already a presheaf diagram, cofiber completions
on the individual clopens suffice to build a single coherent square. -/
theorem exists_cofiber_of_clopen_spans (X : Type u) [TopologicalSpace X] (E : SSet.{u})
    (f : CofiberSquare.span.toSSet ⟶ ClopenPresheaves X E)
    (h : ∀ U : Clopens X, ∃ t : SquareShape ⟶ E,
      CofiberSquare.span.ι ≫ t = f ≫ evalClopen E U ∧ CofiberSquare.IsCofiber t) :
    ∃ s : SquareShape ⟶ ClopenPresheaves X E, CofiberSquare.span.ι ≫ s = f ∧
      ∀ U : Clopens X, CofiberSquare.IsCofiber (s ≫ evalClopen E U) := by
  apply Exists.elim (CofiberSquare.exists_pointwise_cofiber_of_span f ?_)
  · rintro s ⟨hs, hU⟩
    exact ⟨s, hs, fun U ↦ hU (nerveEquiv.symm (Opposite.op U))⟩
  · intro x
    obtain ⟨U, rfl⟩ := (nerveEquiv (C := (Clopens X)ᵒᵖ)).symm.surjective x
    exact h U.unop

/-- With cofibers in the coefficients, a presheaf arrow admits a cofiber in the
presheaf category which computes the cofiber at every clopen. -/
theorem exists_clopen_presheaf_cofiber (X : Type u) [TopologicalSpace X] (E : SSet.{u})
    [Quasicategory E]
    (hE : ∀ f : Δ[1] ⟶ E, ∃ s : SquareShape ⟶ E, SSet.ι₀ ≫ s = f ∧ CofiberSquare.IsCofiber s)
    (f : Δ[1] ⟶ ClopenPresheaves X E) :
    ∃ s : SquareShape ⟶ ClopenPresheaves X E, SSet.ι₀ ≫ s = f ∧ CofiberSquare.IsCofiber s ∧
      ∀ U : Clopens X, CofiberSquare.IsCofiber (s ≫ evalClopen E U) := by
  obtain ⟨s, hs, hg, hp⟩ := CofiberSquare.exists_diagram_cofiber hE f
  exact ⟨s, hs, hg, fun U ↦ hp (nerveEquiv.symm (Opposite.op U))⟩

/-- info: 'HigherAlgebraExamples.exists_clopen_presheaf_cofiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HigherAlgebraExamples.exists_clopen_presheaf_cofiber

end HigherAlgebraExamples
