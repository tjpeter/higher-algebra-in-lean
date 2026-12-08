module

public import HigherAlgebra.BoundaryExtension
public import HigherAlgebra.DiagramInterchange
public import HigherAlgebra.PointwisePushout

/-!
# Pointwise universal properties in diagram categories

In a boundary lifting problem for a diagram, each missing simplex of the
parameter prism projects onto the whole standard simplex. Its first and last
vertices therefore lie over the corresponding endpoints.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Limits SSet
open scoped Simplicial

namespace HigherAlgebra

universe u

namespace BoundaryTest


private theorem first_preserved (d n : ℕ) (s : Fin (d + 2) →o Fin (n + 2))
    (hs : Function.Surjective s) : s 0 = 0 := by
  obtain ⟨i, hi⟩ := hs 0
  exact le_antisymm ((s.monotone (Fin.zero_le i)).trans_eq hi) (Fin.zero_le _)

private theorem last_preserved (d n : ℕ) (s : Fin (d + 2) →o Fin (n + 2))
    (hs : Function.Surjective s) : s (Fin.last _) = Fin.last _ := by
  obtain ⟨i, hi⟩ := hs (Fin.last _)
  exact le_antisymm (Fin.le_last _) (hi ▸ s.monotone (Fin.le_last i))

/-- Boundary tests based at an endpoint assemble in the simplicial internal hom. -/
theorem fillsAt_diagram {K D E : SSet.{u}} (p : D ⟶ E) (v : (Diagram K D) _⦋0⦌)
    (index : (n : ℕ) → Fin (n + 2))
    (ends : ∀ (d n : ℕ) (s : Fin (d + 2) →o Fin (n + 2)), Function.Surjective s →
      s (index d) = index n)
    (h : ∀ k : K _⦋0⦌, FillsAt p ((Diagram.eval D k).app _ v) index) :
    FillsAt ((ihom K).map p) v index := by
  intro n a b sq hv
  let i := K ◁ (boundary (n + 1)).ι
  have outer : CommSq (uncurry a) i p (uncurry b) :=
    ⟨by rw [← uncurry_natural_right, sq.w, uncurry_natural_left]⟩
  have : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y e
    change (x.1, x.2.val) = (y.1, y.2.val) at e
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    exact Prod.ext h₁ (Subtype.ext h₂)
  have : outer.HasLift := hasLift_of_cells outer (by
    intro d c t s prescribed
    have surj : Function.Surjective (stdSimplex.asOrderHom c.simplex.2) := by
      by_contra hn
      exact c.notMem ⟨⟨c.simplex.1, ⟨c.simplex.2, hn⟩⟩, rfl⟩
    cases d with
    | zero =>
      have := Fintype.card_le_of_surjective _ surj
      simp only [Fintype.card_fin] at this
      omega
    | succ d =>
      let w := vertex d (index d)
      let k : K _⦋0⦌ := (c.map.app _ w.val).1
      let u : (K ⊗ (boundary (n + 1)).toSSet) _⦋0⦌ := ⟨k, vertex n (index n)⟩
      have same : c.map.app _ w.val = i.app _ u := by
        refine Prod.ext rfl (stdSimplex.obj₀Equiv.injective ?_)
        exact ends d n _ surj
      apply h k d t _ s
      rw [prescribed w u same]
      exact (Diagram.uncurry_vertex a k _).trans (congrArg ((Diagram.eval D k).app _ ·) hv))
  refine ⟨⟨{ l := curry outer.lift
             fac_left := ?_
             fac_right := ?_ }⟩⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    exact outer.fac_left
  · apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry]
    exact outer.fac_right

theorem initial_diagram {K D E : SSet.{u}} (p : D ⟶ E) (v : (Diagram K D) _⦋0⦌)
    (h : ∀ k : K _⦋0⦌, FillsAt p ((Diagram.eval D k).app _ v) (fun _ ↦ 0)) :
    FillsAt ((ihom K).map p) v (fun _ ↦ 0) :=
  fillsAt_diagram p v _ first_preserved h

theorem final_diagram {K D E : SSet.{u}} (p : D ⟶ E) (v : (Diagram K D) _⦋0⦌)
    (h : ∀ k : K _⦋0⦌, FillsAt p ((Diagram.eval D k).app _ v) (fun n ↦ Fin.last (n + 1))) :
    FillsAt ((ihom K).map p) v (fun n ↦ Fin.last (n + 1)) :=
  fillsAt_diagram p v _ last_preserved h

/-- Transport a relative boundary test across commuting isomorphisms. -/
theorem of_iso {D E D' E' : SSet.{u}} {p : D ⟶ E} {q : D' ⟶ E'}
    (l : D ≅ D') (r : E ≅ E') (comm : p ≫ r.hom = l.hom ≫ q)
    (x : D _⦋0⦌) (index : (n : ℕ) → Fin (n + 2)) (h : FillsAt q (l.hom.app _ x) index) :
    FillsAt p x index := by
  intro n a b s hv
  let s' : CommSq (a ≫ l.hom) (boundary (n + 1)).ι q (b ≫ r.hom) :=
    ⟨by rw [Category.assoc, ← comm, ← Category.assoc, s.w, Category.assoc]⟩
  have : s'.HasLift := h n _ _ s' (congrArg (l.hom.app _ ·) hv)
  refine ⟨⟨{ l := s'.lift ≫ l.inv
             fac_left := by rw [← Category.assoc, s'.fac_left, Category.assoc, l.hom_inv_id, Category.comp_id]
             fac_right := ?_ }⟩⟩
  apply (cancel_mono r.hom).mp
  rw [Category.assoc, Category.assoc, comm, l.inv_hom_id_assoc, s'.fac_right]

/-- A diagram of zero objects is a zero object in the diagram category. -/
theorem zero_of_evaluations {K C : SSet.{u}} (v : (Diagram K C) _⦋0⦌)
    (h : ∀ k : K _⦋0⦌, IsZeroVertex ((Diagram.eval C k).app _ v)) : IsZeroVertex v := by
  let e : (⊤_ SSet.{u}) ≅ Diagram K (⊤_ SSet.{u}) := terminalIsTerminal.uniqueUpToIso
    (IsTerminal.ofUniqueHom (fun X ↦ curry (terminal.from (K ⊗ X))) (fun X f ↦ by
      apply uncurry_injective
      rw [uncurry_curry]
      exact terminalIsTerminal.hom_ext _ _))
  have w : terminal.from (Diagram K C) ≫ e.hom = (Iso.refl _).hom ≫ (ihom K).map (terminal.from C) := by
    apply uncurry_injective
    exact terminalIsTerminal.hom_ext _ _
  exact ⟨of_iso (Iso.refl _) e w v _ (initial_diagram _ v (fun k ↦ (h k).1)),
    of_iso (Iso.refl _) e w v _ (final_diagram _ v (fun k ↦ (h k).2))⟩

end BoundaryTest

namespace CofiberSquare

/-- Levelwise pushout squares satisfy the pushout universal property in the diagram category. -/
theorem isPushout_of_evaluations {K C : SSet.{u}} (s : SquareShape ⟶ Diagram K C)
    (h : ∀ k : K _⦋0⦌, IsPushout (s ≫ Diagram.eval C k)) : IsPushout s := by
  apply BoundaryTest.of_iso (Diagram.interchange SquareShape K C) (Diagram.interchange span.toSSet K C)
    (Diagram.interchange_restrict span.ι)
  apply BoundaryTest.initial_diagram
  intro k
  have he := congrArg (fun f ↦ f.app _ (Diagram.ofMap s)) (Diagram.interchange_eval (S := SquareShape) (C := C) k)
  change (Diagram.eval _ k).app _ ((Diagram.interchange _ _ _).hom.app _ _) = _ at he
  rw [he, Diagram.ofMap_postcomp]
  exact h k

/-- Levelwise cofiber squares are cofiber squares for arbitrary indexing simplicial sets. -/
theorem isCofiber_of_evaluations {K C : SSet.{u}} (s : SquareShape ⟶ Diagram K C)
    (h : ∀ k : K _⦋0⦌, IsCofiber (s ≫ Diagram.eval C k)) : IsCofiber s :=
  ⟨BoundaryTest.zero_of_evaluations _ (fun k ↦ (h k).1), isPushout_of_evaluations s (fun k ↦ (h k).2)⟩

/-- Pointwise existence of pushouts gives a pushout of the given span in the diagram category. -/
theorem exists_pushout {K C : SSet.{u}} (f : span.toSSet ⟶ Diagram K C)
    (h : ∀ x : K _⦋0⦌, ∃ t, span.ι ≫ t = f ≫ Diagram.eval C x ∧ IsPushout t) :
    ∃ s : SquareShape ⟶ Diagram K C, span.ι ≫ s = f ∧ IsPushout s ∧
      ∀ x, IsPushout (s ≫ Diagram.eval C x) := by
  obtain ⟨s, hs, hpt⟩ := exists_pointwise_pushout f h
  exact ⟨s, hs, isPushout_of_evaluations s hpt, hpt⟩

end CofiberSquare
end HigherAlgebra
