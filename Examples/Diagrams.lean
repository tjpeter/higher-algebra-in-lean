import HigherAlgebra

/-! A downstream use of the library. Compare Kerodon, Theorem 1.5.3.7. -/

open CategoryTheory HigherAlgebra SSet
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

-- A map Δ[0] ⟶ K specifies a vertex even for shapes without horn fillers.
example (K C : SSet.{u}) (x : Δ[0] ⟶ K) :
    Diagram.constant K C ≫ Diagram.eval C (SSet.yonedaEquiv x) = 𝟙 C := by
  simp

/-- info: 'HigherAlgebraExamples.diagramIsQuasicategory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms diagramIsQuasicategory

/-- info: 'HigherAlgebra.Diagram.constant_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HigherAlgebra.Diagram.constant_eval

end HigherAlgebraExamples
