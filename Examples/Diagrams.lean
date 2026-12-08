import HigherAlgebra

/-! A downstream use of the library. Compare Kerodon, Theorem 1.5.3.7. -/

open HigherAlgebra SSet
open scoped Simplicial

universe u

namespace HigherAlgebraExamples

/-- Diagrams of arbitrary simplicial shape in a quasicategory form a quasicategory.
The proof is the existing Mathlib instance. -/
theorem diagramIsQuasicategory (K C : SSet.{u}) [Quasicategory C] :
    Quasicategory (Diagram K C) :=
  inferInstance

-- The inner 2-horn has two composable edges and no 2-simplex filling them.
example (C : SSet.{u}) [Quasicategory C] :
    Quasicategory (Diagram Λ[2, 1].toSSet C) :=
  diagramIsQuasicategory _ _

/-- info: 'HigherAlgebraExamples.diagramIsQuasicategory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms diagramIsQuasicategory

end HigherAlgebraExamples
