module

public import HigherAlgebra.CofiberSquare
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Evaluation of cofiber squares in discretely indexed diagrams

An evaluation on a discrete family is a product projection. To transport a
boundary-lifting test to one factor, hold the other coordinates at the vertex
where the original lifting test is based.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Limits SSet
open scoped Simplicial

namespace HigherAlgebra

universe u

/-- The discrete simplicial set on a type, constant in every degree. -/
abbrev discreteShape (I : Type u) : SSet.{u} := (Functor.const _).obj I

namespace Diagram

variable {I : Type u} {T C : SSet.{u}}

/-- Uncurried map of an independently specified family. -/
private def assemble (f : I → (T ⟶ C)) : discreteShape I ⊗ T ⟶ C where
  app n := ↾fun p ↦ (f p.1).app n p.2
  naturality _ _ g := by
    ext ⟨i, t⟩
    exact NatTrans.naturality_apply (f i) g t

/-- Evaluation on a discrete indexing shape exhibits the diagram simplicial set as a product. -/
def discreteProduct (I : Type u) (C : SSet.{u}) :
    IsLimit (Fan.mk (Diagram (discreteShape I) C) (fun i : I ↦ eval C (K := discreteShape I) i)) :=
  Fan.IsLimit.mk _ (fun s ↦ curry (assemble s.proj)) (by
    intro s i
    change curry _ ≫ eval C _ = _
    rw [comp_eval, uncurry_curry]
    rfl) (by
    intro s m hm
    apply uncurry_injective
    rw [uncurry_curry]
    ext n ⟨i, t⟩
    have h := hm i
    change m ≫ eval C (K := discreteShape I) i = s.proj i at h
    rw [comp_eval] at h
    exact congrArg (fun f ↦ f.app n t) h)

end Diagram

namespace BoundaryTest

section

variable {I : Type u} {D E : SSet.{u}} (π : I → (D ⟶ E))
    (hπ : IsLimit (Fan.mk D π)) (v : D _⦋0⦌) (i : I)

/-- Insert the varying coordinate into a product, fixing each other coordinate at `v`. -/
private noncomputable def insertAt : E ⟶ D := by
  classical
  exact Fan.IsLimit.lift hπ (fun j ↦ if j = i then 𝟙 E else SSet.const ((π j).app _ v))

private theorem insertAt_proj (j : I) [Decidable (j = i)] :
    insertAt π hπ v i ≫ π j = if j = i then 𝟙 E else SSet.const ((π j).app _ v) := by
  classical
  change Fan.IsLimit.lift hπ _ ≫ (Fan.mk D π).proj j = _
  rw [Fan.IsLimit.fac]
  split <;> simp_all

private theorem insertAt_base :
    (insertAt π hπ v i).app _ ((π i).app _ v) = v := by
  classical
  apply (SSet.yonedaEquiv (n := ⦋0⦌)).symm.injective
  apply Fan.IsLimit.hom_ext hπ
  intro j
  change yonedaEquiv.symm _ ≫ π j = yonedaEquiv.symm _ ≫ π j
  rw [← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp, Category.assoc, insertAt_proj]
  by_cases h : j = i
  · subst j; simp
  · simp [h]

end

/-- Projection from a product preserves initial- and final-vertex filling tests
relative to a map of products that acts coordinatewise. -/
theorem FillsAt.project {I : Type u} {D E D' E' : SSet.{u}} {p : D ⟶ D'} {q : E ⟶ E'}
    {v : D _⦋0⦌} {index : (n : ℕ) → Fin (n + 2)} (h : FillsAt p v index)
    (π : I → (D ⟶ E)) (ρ : I → (D' ⟶ E'))
    (hπ : IsLimit (Fan.mk D π)) (hρ : IsLimit (Fan.mk D' ρ))
    (comm : ∀ j, p ≫ ρ j = π j ≫ q) (i : I) :
    FillsAt q ((π i).app _ v) index := by
  classical
  let s := insertAt π hπ v i
  let t := insertAt ρ hρ (p.app _ v) i
  have st : s ≫ p = q ≫ t := by
    apply Fan.IsLimit.hom_ext hρ
    intro j
    change (s ≫ p) ≫ ρ j = (q ≫ t) ≫ ρ j
    rw [Category.assoc, comm j, ← Category.assoc, Category.assoc q, insertAt_proj, insertAt_proj]
    by_cases e : j = i
    · simp [e]
    · simp [e]
      exact congrArg (fun z ↦ SSet.const (X := E) z)
        (congrArg (fun f : D ⟶ E' ↦ f.app _ v) (comm j).symm)
  unfold FillsAt at h ⊢
  intro n a b sq ha
  have sq' : CommSq (a ≫ s) (boundary (n + 1)).ι p (b ≫ t) :=
    ⟨by rw [Category.assoc, st, ← Category.assoc, sq.w, Category.assoc]⟩
  have : sq'.HasLift := h n _ _ sq' (by
    change s.app _ (a.app _ _) = v
    rw [ha]
    exact insertAt_base π hπ v i)
  refine ⟨⟨{ l := sq'.lift ≫ π i
             fac_left := ?_
             fac_right := ?_ }⟩⟩
  · rw [← Category.assoc, sq'.fac_left, Category.assoc, insertAt_proj]
    simp
  · rw [Category.assoc, ← comm i, ← Category.assoc, sq'.fac_right, Category.assoc, insertAt_proj]
    simp

/-- A product has the relative boundary-filling property when all its
coordinates do. Fill each projected square and assemble the fillers. -/
theorem fillsAt_of_projections {I : Type u} {D E D' E' : SSet.{u}} {p : D ⟶ D'} {q : E ⟶ E'}
    {v : D _⦋0⦌} {index : (n : ℕ) → Fin (n + 2)}
    (π : I → (D ⟶ E)) (ρ : I → (D' ⟶ E'))
    (hπ : IsLimit (Fan.mk D π)) (hρ : IsLimit (Fan.mk D' ρ))
    (comm : ∀ j, p ≫ ρ j = π j ≫ q) (h : ∀ i, FillsAt q ((π i).app _ v) index) :
    FillsAt p v index := by
  intro n a b sq ha
  have each (j : I) : CommSq (a ≫ π j) (boundary (n + 1)).ι q (b ≫ ρ j) :=
    ⟨by rw [Category.assoc, ← comm j, ← Category.assoc, sq.w, Category.assoc]⟩
  have (j : I) : (each j).HasLift := h j n _ _ (each j) (by
    change (π j).app _ (a.app _ _) = _
    rw [ha])
  let l := Fan.IsLimit.lift hπ fun j ↦ (each j).lift
  have hl (j : I) : l ≫ π j = (each j).lift := Fan.IsLimit.fac hπ _ j
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply Fan.IsLimit.hom_ext hπ
    intro j
    change (_ ≫ l) ≫ π j = _
    rw [Category.assoc, hl]
    exact (each j).fac_left
  · apply Fan.IsLimit.hom_ext hρ
    intro j
    change (l ≫ p) ≫ ρ j = _
    rw [Category.assoc, comm j, ← Category.assoc, hl]
    exact (each j).fac_right

end BoundaryTest

namespace CofiberSquare

variable {I : Type u} {C D : SSet.{u}} (π : I → (D ⟶ C)) (hπ : IsLimit (Fan.mk D π))

include hπ in
/-- A square in a product is a cofiber square exactly when its projections are. -/
theorem product_iff (s : SquareShape ⟶ D) :
    IsCofiber s ↔ ∀ i, IsCofiber (s ≫ π i) := by
  let ρ : I → ((⊤_ SSet.{u}) ⟶ (⊤_ SSet.{u})) := fun _ ↦ 𝟙 _
  have hρ : IsLimit (Fan.mk _ ρ) :=
    Fan.IsLimit.mk _ (fun _ ↦ terminal.from _) (fun _ _ ↦ terminalIsTerminal.hom_ext _ _)
      (fun _ _ _ ↦ terminalIsTerminal.hom_ext _ _)
  have w (j : I) : terminal.from D ≫ ρ j = π j ≫ terminal.from C :=
    terminalIsTerminal.hom_ext _ _
  let src j := (ihom SquareShape).map (π j)
  let tgt j := (ihom span.toSSet).map (π j)
  have hsrc : IsLimit (Fan.mk _ src) := isLimitFanMkObjOfIsLimit _ _ π hπ
  have htgt : IsLimit (Fan.mk _ tgt) := isLimitFanMkObjOfIsLimit _ _ π hπ
  have nat (j : I) : (pre span.ι).app D ≫ tgt j = src j ≫ (pre span.ι).app C :=
    ((pre span.ι).naturality (π j)).symm
  constructor
  · rintro ⟨⟨hz₀, hz₁⟩, hpush⟩ i
    refine ⟨⟨hz₀.project π ρ hπ hρ w i, hz₁.project π ρ hπ hρ w i⟩, ?_⟩
    unfold IsPushout at hpush ⊢
    rw [← Diagram.ofMap_postcomp]
    exact hpush.project src tgt hsrc htgt nat i
  · intro h
    refine ⟨⟨BoundaryTest.fillsAt_of_projections π ρ hπ hρ w (fun i ↦ (h i).1.1),
      BoundaryTest.fillsAt_of_projections π ρ hπ hρ w (fun i ↦ (h i).1.2)⟩, ?_⟩
    apply BoundaryTest.fillsAt_of_projections src tgt hsrc htgt nat
    intro i
    simpa only [src, Diagram.ofMap_postcomp, IsPushout] using (h i).2

/-- Evaluation at any member of a discrete indexing set preserves cofiber squares. -/
theorem eval_discrete {C : SSet.{u}} {s : SquareShape ⟶ Diagram (discreteShape I) C}
    (hs : IsCofiber s) (i : I) : IsCofiber (s ≫ Diagram.eval C (K := discreteShape I) i) :=
  (product_iff _ (Diagram.discreteProduct I C) s).mp hs i

/-- Discretely indexed cofibers exist whenever each component arrow admits one. -/
theorem exists_discrete {C : SSet.{u}} (f : Δ[1] ⟶ Diagram (discreteShape I) C)
    (h : ∀ i : I, ∃ s : SquareShape ⟶ C, SSet.ι₀ ≫ s = f ≫ Diagram.eval C (K := discreteShape I) i ∧
      IsCofiber s) :
    ∃ s : SquareShape ⟶ Diagram (discreteShape I) C, SSet.ι₀ ≫ s = f ∧ IsCofiber s := by
  choose c edge hc using h
  let hπ := Diagram.discreteProduct I C
  let s := Fan.IsLimit.lift hπ c
  have hs (i : I) : s ≫ Diagram.eval C (K := discreteShape I) i = c i := Fan.IsLimit.fac hπ c i
  refine ⟨s, Fan.IsLimit.hom_ext hπ _ _ (fun i ↦ ?_), (product_iff _ hπ s).mpr (fun i ↦ ?_)⟩
  · change (SSet.ι₀ ≫ s) ≫ Diagram.eval C _ = _
    rw [Category.assoc, hs]
    exact edge i
  · change IsCofiber (s ≫ Diagram.eval C (K := discreteShape I) i)
    rw [hs]
    exact hc i

end CofiberSquare
end HigherAlgebra
