module

public import HigherAlgebra.CofiberSquare
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Extending a partial lift over simplicial cells

The relative skeleton attaches the missing nondegenerate simplices. A fixed
partial lift determines the images of its vertices at every subsequent stage.
-/

public section

open CategoryTheory Limits SSet SSet.relativeCellComplexOfMono
open scoped Simplicial

namespace HigherAlgebra.BoundaryTest

universe u

variable {A X D E : SSet.{u}} {a : A ⟶ D} {i : A ⟶ X} {p : D ⟶ E} {b : X ⟶ E}

/-- The boundary of a missing cell may be filled using its already prescribed
vertices. The resulting lift agrees with the original map on the whole of A. -/
theorem hasLift_of_cells [Mono i] (sq : CommSq a i p b)
    (fill : ∀ (d : ℕ) (c : Cell i d) (t : (boundary d).toSSet ⟶ D)
      (s : CommSq t (boundary d).ι p (c.map ≫ b)),
      (∀ (v : (boundary d).toSSet _⦋0⦌) (x : A _⦋0⦌),
        c.map.app _ v.val = i.app _ x → t.app _ v = a.app _ x) → s.HasLift) :
    sq.HasLift := by
  let R := relativeCellComplexOfMono i
  let j (d : ℕ) : A ⟶ (skeletonOfMono i d).toSSet := Subcomplex.lift i le_sup_left
  let Stage (d : ℕ) := {g : (skeletonOfMono i d).toSSet ⟶ D //
    j d ≫ g = a ∧ g ≫ p = (skeletonOfMono i d).ι ≫ b}
  let e : (skeletonOfMono i 0).toSSet ≅ A := R.isoBot
  have j0 : j 0 = e.inv := by
    apply (cancel_mono (skeletonOfMono i 0).ι).mp
    exact R.fac.symm
  let start : Stage 0 := ⟨e.hom ≫ a, by rw [j0, Iso.inv_hom_id_assoc], by
    apply (cancel_epi e.inv).mp
    rw [← Category.assoc, e.inv_hom_id_assoc, ← Category.assoc, ← j0]
    exact sq.w⟩
  have step (d : ℕ) (g : Stage d) : ∃ h : Stage (d + 1), r i d ≫ h.val = g.val := by
    let bd (c : Cell i d) := c.ιSigmaBoundary ≫ t i d
    have bd_eq (c : Cell i d) : bd c ≫ (skeletonOfMono i d).ι = (boundary d).ι ≫ c.map := by
      simp [bd, t]
    let s (c : Cell i d) : CommSq (bd c ≫ g.val) (boundary d).ι p (c.map ≫ b) :=
      ⟨by rw [Category.assoc, g.property.2, ← Category.assoc, bd_eq, Category.assoc]⟩
    have (c : Cell i d) : (s c).HasLift := fill d c _ _ (by
      intro v x hv
      have eqv : (bd c).app _ v = (j d).app _ x := Subtype.ext
        ((congrArg (fun f ↦ f.app _ v) (bd_eq c)).trans hv)
      change g.val.app _ ((bd c).app _ v) = _
      rw [eqv]
      exact congrArg (fun f ↦ f.app _ x) g.property.1)
    let z := Sigma.desc (fun c ↦ (s c).lift)
    have comm : t i d ≫ g.val = l i d ≫ z := by
      ext c : 1
      change c.ιSigmaBoundary ≫ _ = _
      calc
        _ = bd c ≫ g.val := (Category.assoc _ _ _).symm
        _ = (boundary d).ι ≫ (s c).lift := (s c).fac_left.symm
        _ = _ := by
          symm
          calc
            _ = (c.ιSigmaBoundary ≫ l i d) ≫ z := (Category.assoc _ _ _).symm
            _ = ((boundary d).ι ≫ c.ιSigmaStdSimplex) ≫ z := congrArg (· ≫ z) c.ι_l
            _ = _ := (Category.assoc _ _ _).trans (congrArg ((boundary d).ι ≫ ·)
              (Sigma.ι_comp_desc _ _))
    let ext := (isPushout i d).desc g.val z comm
    have ext_left : r i d ≫ ext = g.val := (isPushout i d).inl_desc _ _ _
    have ext_cell : relativeCellComplexOfMono.b i d ≫ ext = z := (isPushout i d).inr_desc _ _ _
    refine ⟨⟨ext, ?_, ?_⟩, ext_left⟩
    · change (j d ≫ r i d) ≫ ext = a
      rw [Category.assoc, ext_left, g.property.1]
    · apply (isPushout i d).hom_ext
      · rw [← Category.assoc, ext_left]
        exact g.property.2
      · ext c : 1
        change c.ιSigmaStdSimplex ≫ _ = _
        rw [← Category.assoc (relativeCellComplexOfMono.b i d), ext_cell,
          ← Category.assoc, Sigma.ι_comp_desc]
        exact (s c).fac_right.trans (by simp)
  let g (d : ℕ) : Stage d := Nat.rec start (fun d h ↦ (step d h).choose) d
  let cone : Cocone R.F := ⟨D, NatTrans.ofSequence (fun d ↦ (g d).val)
    (fun d ↦ by
      change r i d ≫ (g (d + 1)).val = (g d).val ≫ 𝟙 _
      rw [Category.comp_id]
      exact (step d (g d)).choose_spec)⟩
  let m := R.isColimit.desc cone
  have hm (d : ℕ) : (skeletonOfMono i d).ι ≫ m = (g d).val := R.isColimit.fac cone d
  refine ⟨⟨{ l := m
             fac_left := ?_
             fac_right := ?_ }⟩⟩
  · change (j 0 ≫ (skeletonOfMono i 0).ι) ≫ m = _
    rw [Category.assoc, hm, (g 0).property.1]
  · apply R.isColimit.hom_ext
    intro d
    change (skeletonOfMono i d).ι ≫ m ≫ p = _
    rw [← Category.assoc, hm]
    exact (g d).property.2

end HigherAlgebra.BoundaryTest
