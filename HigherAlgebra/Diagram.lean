module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Diagrams indexed by a simplicial set

We use the simplicial internal hom for Lurie's functor category. Mathlib already
supplies the quasicategory instance when the target is a quasicategory, for
arbitrary indexing simplicial sets (Kerodon, Tag 0066).
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial

namespace HigherAlgebra

universe u

/-- The simplicial set of diagrams of shape `K` in `C`, written Fun(K, C) in
Higher Algebra. An n-simplex is a simplicial map from Δ[n] × K to C. -/
abbrev Diagram (K C : SSet.{u}) : SSet.{u} := (ihom K).obj C

namespace Diagram

/-- Evaluate a diagram at the vertex `x`, equivalently a simplicial map `Δ[0] ⟶ K`. -/
def eval {K : SSet.{u}} (C : SSet.{u}) (x : K _⦋0⦌) : Diagram K C ⟶ C :=
  lift (SSet.const x) (𝟙 _) ≫ (ihom.ev K).app C

/-- The constant-diagram map sends each simplex of `C` to the family constant in `K`. -/
def constant (K C : SSet.{u}) : C ⟶ Diagram K C :=
  curry (snd K C)

/-- Evaluation of a family of diagrams restricts its uncurried map along `t ↦ (x, t)`. -/
theorem comp_eval {K C T : SSet.{u}} (F : T ⟶ Diagram K C) (x : K _⦋0⦌) :
    F ≫ eval C x = lift (SSet.const x) (𝟙 T) ≫ uncurry F := by
  simp [eval, comp_lift_assoc, uncurry_eq]

/-- The vertex representing a map `P : K ⟶ C` evaluates to its value `P(x)`. -/
theorem eval_vertex {K C : SSet.{u}} (P : K ⟶ C) (x : K _⦋0⦌) :
    curry (fst K Δ[0] ≫ P) ≫ eval C x = SSet.const (P.app _ x) := by
  rw [comp_eval, uncurry_curry, lift_fst_assoc, SSet.const_comp]

/-- Evaluation retracts the constant-diagram map as an equality of simplicial maps. -/
@[simp] theorem constant_eval {K : SSet.{u}} (C : SSet.{u}) (x : K _⦋0⦌) :
    constant K C ≫ eval C x = 𝟙 C := by
  rw [comp_eval, constant, uncurry_curry, lift_snd]

end Diagram

end HigherAlgebra
