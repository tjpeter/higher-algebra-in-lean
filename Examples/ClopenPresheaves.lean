import HigherAlgebra
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Topology.Sets.Closeds

/-! The ambient presheaf category in the Stone-space application. -/

open CategoryTheory HigherAlgebra SSet TopologicalSpace

universe u

namespace HigherAlgebraExamples

/-- Presheaves on the poset of clopen subsets, indexed by reverse inclusion.
The construction makes sense for every topological space. -/
abbrev ClopenPresheaves (X : Type u) [TopologicalSpace X] (E : SSet.{u}) : SSet.{u} :=
  Diagram (nerve (Clopens X)ᵒᵖ) E

example (X : Type u) [TopologicalSpace X] (E : SSet.{u}) [Quasicategory E] :
    Quasicategory (ClopenPresheaves X E) := inferInstance

end HigherAlgebraExamples
