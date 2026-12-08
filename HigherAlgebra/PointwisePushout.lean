module

public import HigherAlgebra.CofiberSquare

/-!
# Coherent pushouts of a family of spans

For restriction from squares to spans, a pushout square is a relatively initial
vertex. Restricting to such vertices over the spans admitting pushouts gives a
trivial Kan fibration. This proves the existence of pointwise completions for
arbitrary parameter shapes, including relative to a prescribed subfamily.
-/

@[expose] public section

open CategoryTheory MonoidalClosed SSet
open scoped Simplicial

namespace HigherAlgebra

universe u

namespace VertexSubcomplex

variable {D E : SSet.{u}} (p : D ⟶ E) (P : D _⦋0⦌ → Prop)

/-- The vertices of the base that admit a lift satisfying `P`. -/
def admits (y : E _⦋0⦌) : Prop := ∃ x, P x ∧ p.app _ x = y

/-- Restrict source and target to the full subsets on the selected vertices and their images. -/
def toImage : (on P).toSSet ⟶ (on (admits p P)).toSSet :=
  lift _ ((on P).ι ≫ p) fun x ↦ ⟨x.val, (mem_zero P _).mp x.property, rfl⟩

@[reassoc (attr := simp)] theorem toImage_ι :
    toImage p P ≫ (on (admits p P)).ι = (on P).ι ≫ p := rfl

/-- If the chosen vertices fill positive-dimensional boundaries over `p` at
the distinguished vertex, the map to their full image lifts against every mono. -/
theorem rlp_toImage (index : (n : ℕ) → Fin (n + 2))
    (fills : ∀ x, P x → BoundaryTest.FillsAt p x index) :
    (MorphismProperty.monomorphisms SSet).rlp (toImage p P) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  constructor
  intro a b sq
  cases n with
  | zero =>
    obtain ⟨x, hx, he⟩ := (mem_zero _ _).mp (yonedaEquiv b).property
    let v : (on P).toSSet _⦋0⦌ := ⟨x, (mem_zero P _).mpr hx⟩
    refine ⟨⟨{ l := yonedaEquiv.symm v
               fac_left := ?_
               fac_right := ?_ }⟩⟩
    · have : Subsingleton ((boundary.{u} 0).toSSet ⟶ (on P).toSSet) := by
        rw [boundary_zero]
        infer_instance
      exact Subsingleton.elim _ _
    · apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact Subtype.ext he
  | succ n =>
    let w := a.app _ (BoundaryTest.vertex n (index n))
    have outer : CommSq (a ≫ (on P).ι) (boundary (n + 1)).ι p
        (b ≫ (on (admits p P)).ι) :=
      ⟨by simpa only [Category.assoc, toImage_ι] using
        congrArg (fun f ↦ f ≫ (on (admits p P)).ι) sq.w⟩
    have : outer.HasLift := fills w.val ((mem_zero P _).mp w.property) n _ _ outer rfl
    have good (v : Δ[n + 1] _⦋0⦌) : P (outer.lift.app _ v) := by
      let v' : (boundary (n + 1)).toSSet _⦋0⦌ :=
        ⟨v, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩
      have hv := congrArg (fun f ↦ f.app _ v') outer.fac_left
      exact hv.symm ▸ (mem_zero P _).mp (a.app _ v').property
    refine ⟨⟨{ l := lift P outer.lift good
               fac_left := ?_
               fac_right := ?_ }⟩⟩
    · apply (cancel_mono (on P).ι).mp
      simpa only [Category.assoc, lift_ι] using outer.fac_left
    · apply (cancel_mono (on (admits p P)).ι).mp
      simpa only [Category.assoc, toImage_ι, lift_ι_assoc] using outer.fac_right

/-- Extend a selected family on a subshape whenever every base vertex has a
selected lift. The given subfamily and the base map are preserved exactly. -/
theorem exists_relative {L K : SSet.{u}} (index : (n : ℕ) → Fin (n + 2))
    (fills : ∀ x, P x → BoundaryTest.FillsAt p x index) (j : L ⟶ K) [Mono j]
    (a : L ⟶ D) (b : K ⟶ E) (comm : a ≫ p = j ≫ b)
    (ha : ∀ x, P (a.app _ x)) (hb : ∀ y, admits p P (b.app _ y)) :
    ∃ g : K ⟶ D, j ≫ g = a ∧ g ≫ p = b ∧ ∀ y, P (g.app _ y) := by
  have : HasLiftingProperty j (toImage p P) := rlp_toImage p P index fills j inferInstance
  let sq : CommSq (lift P a ha) j (toImage p P) (lift _ b hb) :=
    ⟨(cancel_mono (on (admits p P)).ι).mp (by simpa using comm)⟩
  refine ⟨sq.lift ≫ (on P).ι, ?_, ?_, fun y ↦ (mem_zero P _).mp (sq.lift.app _ y).property⟩
  · rw [← Category.assoc, sq.fac_left, lift_ι]
  · rw [Category.assoc, ← toImage_ι, ← Category.assoc, sq.fac_right, lift_ι]

end VertexSubcomplex

namespace BoundaryTest

/-- In a pointed quasicategory the full subcategory of zero objects is a
contractible Kan complex. Its map to a point lifts against every mono. -/
theorem rlp_zero_objects {C : SSet.{u}} (h : ∃ z : C _⦋0⦌, IsZeroVertex z) :
    (MorphismProperty.monomorphisms SSet).rlp
      (Limits.terminal.from (VertexSubcomplex.on (IsZeroVertex (D := C))).toSSet) := by
  obtain ⟨z, hz⟩ := h
  intro L K j hj
  have : Mono j := hj
  constructor
  intro a b _
  obtain ⟨g, hg, _, hgood⟩ := VertexSubcomplex.exists_relative (Limits.terminal.from C)
    IsZeroVertex _ (fun _ hx ↦ hx.1) j (a ≫ (VertexSubcomplex.on _).ι) b
    (Limits.terminalIsTerminal.hom_ext _ _) (fun x ↦ (VertexSubcomplex.mem_zero _ _).mp
      (a.app _ x).property) (fun y ↦ ⟨z, hz, by
        apply (yonedaEquiv (n := ⦋0⦌)).symm.injective
        exact Limits.terminalIsTerminal.hom_ext _ _⟩)
  refine ⟨⟨{ l := VertexSubcomplex.lift IsZeroVertex g hgood
             fac_left := ?_
             fac_right := Limits.terminalIsTerminal.hom_ext _ _ }⟩⟩
  apply (cancel_mono (VertexSubcomplex.on _).ι).mp
  simpa only [Category.assoc, VertexSubcomplex.lift_ι] using hg

end BoundaryTest

namespace CofiberSquare

/-- The top edge regarded as part of the span. -/
noncomputable def topInSpan : Δ[1] ⟶ span.{u}.toSSet :=
  Subcomplex.lift SSet.ι₀ (by
    rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
    apply (Subcomplex.mem_unionProd_iff _ _ _).mpr
    exact Or.inl ((stdSimplex.mem_face_iff _ _).mpr (fun i ↦ by simp)))

@[simp] theorem topInSpan_ι : topInSpan.{u} ≫ span.ι = SSet.ι₀ := rfl

/-- The full subcategory of spans that admit a cofiber completion. -/
def completableSpans (C : SSet.{u}) : (Diagram span.toSSet C).Subcomplex :=
  VertexSubcomplex.on (VertexSubcomplex.admits ((pre span.ι).app C)
    (fun v ↦ IsCofiber (Diagram.vertexMap v)))

/-- A span belongs to the base exactly when it extends to a cofiber square. -/
theorem mem_completableSpans {C : SSet.{u}} (f : span.toSSet ⟶ C) :
    Diagram.ofMap f ∈ (completableSpans C).obj _ ↔
      ∃ t : SquareShape ⟶ C, span.ι ≫ t = f ∧ IsCofiber t := by
  rw [completableSpans, VertexSubcomplex.mem_zero]
  constructor
  · rintro ⟨v, hv, he⟩
    refine ⟨Diagram.vertexMap v, ?_, hv⟩
    rw [← Diagram.ofMap_vertexMap v, Diagram.ofMap_precomp] at he
    simpa only [Diagram.vertexMap_ofMap] using congrArg Diagram.vertexMap he
  · rintro ⟨t, ht, h⟩
    exact ⟨Diagram.ofMap t, by simpa only [Diagram.vertexMap_ofMap], by rw [Diagram.ofMap_precomp, ht]⟩

/-- Pass from a cofiber square to its top and left edges. -/
def toSpan (C : SSet.{u}) :
    (Diagram.fullSubcomplex (IsCofiber (C := C))).toSSet ⟶ (completableSpans C).toSSet :=
  VertexSubcomplex.toImage ((pre span.ι).app C) _

/-- Forget the left leg of a span admitting a cofiber completion. -/
noncomputable def spanToArrow (C : SSet.{u}) :
    (completableSpans C).toSSet ⟶ Diagram Δ[1] C :=
  (completableSpans C).ι ≫ (pre topInSpan).app C

theorem toSpan_spanToArrow (C : SSet.{u}) : toSpan C ≫ spanToArrow C = forget C := by
  let ι := (Diagram.fullSubcomplex (IsCofiber (C := C))).ι
  change (ι ≫ (pre span.ι).app C) ≫ (pre topInSpan).app C = ι ≫ (pre SSet.ι₀).app C
  rw [Category.assoc, ← NatTrans.comp_app, ← pre_map, topInSpan_ι]

/-- Choosing a pushout completion over a completable pointed span is a
trivial Kan fibration, with no existence assumption on unrelated spans. -/
theorem rlp_toSpan (C : SSet.{u}) : (MorphismProperty.monomorphisms SSet).rlp (toSpan C) :=
  VertexSubcomplex.rlp_toImage ((pre span.ι).app C) (fun v ↦ IsCofiber (Diagram.vertexMap v))
    (fun _ ↦ 0) fun v h ↦ by
    simpa only [IsPushout, Diagram.ofMap_vertexMap] using h.2

/-- The coefficient lifting property of HA 1.1.1.7 reduces exactly to
extending the left leg of a span that admits a cofiber completion. -/
theorem rlp_forget_iff_spanToArrow (C : SSet.{u}) :
    (MorphismProperty.monomorphisms SSet).rlp (forget C) ↔
      (MorphismProperty.monomorphisms SSet).rlp (spanToArrow C) := by
  rw [← toSpan_spanToArrow]
  constructor
  · intro h L K j hj
    constructor
    intro a b sq
    have : HasLiftingProperty (Limits.initial.to L) (toSpan C) :=
      rlp_toSpan C _ inferInstance
    let top : CommSq (Limits.initial.to _) (Limits.initial.to L) (toSpan C) a :=
      ⟨Limits.initialIsInitial.hom_ext _ _⟩
    have : HasLiftingProperty j (toSpan C ≫ spanToArrow C) := h j hj
    let outer : CommSq top.lift j (toSpan C ≫ spanToArrow C) b :=
      ⟨by rw [← Category.assoc, top.fac_right, sq.w]⟩
    exact ⟨⟨{ l := outer.lift ≫ toSpan C
              fac_left := by rw [← Category.assoc, outer.fac_left, top.fac_right]
              fac_right := by rw [Category.assoc, outer.fac_right] }⟩⟩
  · exact fun h ↦ (MorphismProperty.monomorphisms SSet).rlp.comp_mem _ _ (rlp_toSpan C) h

private theorem exists_pointwise_completion {K C : SSet.{u}} (P : (SquareShape ⟶ C) → Prop)
    (pushout : ∀ t, P t → IsPushout t) (f : span.toSSet ⟶ Diagram K C)
    (h : ∀ x : K _⦋0⦌, ∃ t, span.ι ≫ t = f ≫ Diagram.eval C x ∧ P t) :
    ∃ s : SquareShape ⟶ Diagram K C, span.ι ≫ s = f ∧ ∀ x, P (s ≫ Diagram.eval C x) := by
  let p := (pre span.ι).app C
  let V := fun v ↦ P (Diagram.vertexMap v)
  have fills (v) (hv : V v) : BoundaryTest.FillsAt p v (fun _ ↦ 0) := by
    simpa only [IsPushout, Diagram.ofMap_vertexMap] using pushout _ hv
  let b := Diagram.transpose f
  have hb (x : K _⦋0⦌) : VertexSubcomplex.admits p V (b.app _ x) := by
    obtain ⟨t, ht, hP⟩ := h x
    refine ⟨Diagram.ofMap t, ?_, ?_⟩
    · simpa only [V, Diagram.vertexMap_ofMap] using hP
    · change ((pre span.ι).app C).app _ _ = _
      rw [Diagram.ofMap_precomp, ht, ← Diagram.transpose_transpose f,
        Diagram.transpose_eval, Diagram.ofMap_vertexMap]
  let j := (⊥ : K.Subcomplex).ι
  obtain ⟨g, _, hg, good⟩ := VertexSubcomplex.exists_relative p V _ fills j
    (Subcomplex.isInitialBot.to _) b (Subsingleton.elim _ _) (fun x ↦ False.elim x.property) hb
  refine ⟨Diagram.transpose g, ?_, fun x ↦ ?_⟩
  · rw [← Diagram.transpose_pre]
    exact (congrArg Diagram.transpose hg).trans (Diagram.transpose_transpose f)
  · rw [Diagram.transpose_eval]
    exact good x

/-- A family of spans with a pushout at every vertex has one coherent
completion whose evaluations are pushout squares. -/
theorem exists_pointwise_pushout {K C : SSet.{u}} (f : span.toSSet ⟶ Diagram K C)
    (h : ∀ x : K _⦋0⦌, ∃ t, span.ι ≫ t = f ≫ Diagram.eval C x ∧ IsPushout t) :
    ∃ s : SquareShape ⟶ Diagram K C, span.ι ≫ s = f ∧ ∀ x, IsPushout (s ≫ Diagram.eval C x) :=
  exists_pointwise_completion IsPushout (fun _ h ↦ h) f h

/-- For a family with the entire pointed span specified, existence of a cofiber
completion at each vertex suffices. Both legs of the given span are preserved. -/
theorem exists_pointwise_cofiber_of_span {K C : SSet.{u}} (f : span.toSSet ⟶ Diagram K C)
    (h : ∀ x : K _⦋0⦌, ∃ t, span.ι ≫ t = f ≫ Diagram.eval C x ∧ IsCofiber t) :
    ∃ s : SquareShape ⟶ Diagram K C, span.ι ≫ s = f ∧ ∀ x, IsCofiber (s ≫ Diagram.eval C x) :=
  exists_pointwise_completion IsCofiber (fun _ h ↦ h.2) f h

end CofiberSquare

end HigherAlgebra
