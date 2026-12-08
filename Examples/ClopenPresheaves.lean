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

end HigherAlgebraExamples
