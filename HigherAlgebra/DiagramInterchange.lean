module

public import HigherAlgebra.DiagramExtension

/-! Interchanging two indexing shapes in iterated simplicial diagram categories. -/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed
open scoped Simplicial

namespace HigherAlgebra.Diagram

universe u

variable {T U K S S' C : SSet.{u}}

private def swapFactors (S K T : SSet.{u}) : S ⊗ (K ⊗ T) ⟶ K ⊗ (S ⊗ T) where
  app _ := ↾fun x ↦ (x.2.1, x.1, x.2.2)
  naturality _ _ _ := rfl

private def swapFamily (f : T ⟶ Diagram S (Diagram K C)) : T ⟶ Diagram K (Diagram S C) :=
  curry (curry (swapFactors S K T ≫ uncurry (uncurry f)))

private theorem swapFamily_twice (f : T ⟶ Diagram S (Diagram K C)) : swapFamily (swapFamily f) = f := by
  apply uncurry_injective
  apply uncurry_injective
  simp only [swapFamily, uncurry_curry]
  ext n x
  rfl

private theorem swapFamily_comp (g : U ⟶ T) (f : T ⟶ Diagram S (Diagram K C)) :
    swapFamily (g ≫ f) = g ≫ swapFamily f := by
  apply uncurry_injective
  apply uncurry_injective
  simp only [swapFamily, uncurry_natural_left, uncurry_curry]
  ext n x
  rfl

/-- The exponential law interchanging the indexing shapes of a diagram of diagrams. -/
def interchange (S K C : SSet.{u}) : Diagram S (Diagram K C) ≅ Diagram K (Diagram S C) where
  hom := swapFamily (𝟙 _)
  inv := swapFamily (𝟙 _)
  hom_inv_id := by rw [← swapFamily_comp, Category.comp_id, swapFamily_twice]
  inv_hom_id := by rw [← swapFamily_comp, Category.comp_id, swapFamily_twice]

private theorem comp_interchange (f : T ⟶ Diagram S (Diagram K C)) :
    f ≫ (interchange S K C).hom = swapFamily f := by
  change f ≫ swapFamily (𝟙 _) = _
  rw [← swapFamily_comp, Category.comp_id]

/-- Restricting one indexing shape commutes with interchange. -/
theorem interchange_restrict (i : S' ⟶ S) :
    (pre i).app (Diagram K C) ≫ (interchange S' K C).hom =
      (interchange S K C).hom ≫ (ihom K).map ((pre i).app C) := by
  rw [comp_interchange]
  change _ = swapFamily (𝟙 _) ≫ _
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_pre_app]
  simp only [swapFamily, uncurry_curry, uncurry_pre, uncurry_natural_left, uncurry_id_eq_ev]
  ext n x
  rfl

/-- After interchange, evaluation in the outer shape evaluates every value of the original diagram. -/
theorem interchange_eval (k : K _⦋0⦌) :
    (interchange S K C).hom ≫ eval (Diagram S C) k = (ihom S).map (eval C k) := by
  change swapFamily (𝟙 _) ≫ _ = _
  rw [comp_eval]
  apply uncurry_injective
  simp only [swapFamily, uncurry_curry, uncurry_natural_left, uncurry_ihom_map,
    uncurry_id_eq_ev]
  rw [comp_eval]
  ext n x
  rfl

end HigherAlgebra.Diagram
