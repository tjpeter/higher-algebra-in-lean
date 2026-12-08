module

public import HigherAlgebra.PointwiseUniversal

/-!
# The forgetful map from cofiber squares to arrows

An extension problem for the missing leg is a prism on the span, relative to
its top edge and the parameter boundary. The final vertex of every missing
simplex lies at the zero corner of the prescribed final span.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Limits SSet
open scoped Simplicial

namespace HigherAlgebra

universe u

namespace BoundaryTest

/-- If every simplex outside a subshape ends at a vertex where the diagram is
final, then the diagram is relatively final for restriction to that subshape. -/
theorem final_restriction {S C : SSet.{u}} (J : S.Subcomplex) (v : (Diagram S C) _⦋0⦌)
    (h : ∀ (d : ℕ) (z : S _⦋d + 1⦌), z ∉ J.obj _ →
      FillsAt (terminal.from C)
        ((Diagram.eval C ((yonedaEquiv.symm z).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _)))).app _ v)
        (fun n ↦ Fin.last (n + 1))) :
    FillsAt ((pre J.ι).app C) v (fun n ↦ Fin.last (n + 1)) := by
  intro n a b sq hv
  let B := boundary.{u} (n + 1)
  let U := J.unionProd B
  let po := Subcomplex.unionProd.isPushout J B
  have comm : (J.ι ▷ B.toSSet) ≫ uncurry a = J.toSSet ◁ B.ι ≫ uncurry b := by
    rw [← uncurry_pre_app, sq.w, uncurry_natural_left]
  let g := po.desc (uncurry a) (uncurry b) comm
  have hl : Subcomplex.unionProd.ι₁ J B ≫ g = uncurry a := po.inl_desc _ _ _
  have hr : Subcomplex.unionProd.ι₂ J B ≫ g = uncurry b := po.inr_desc _ _ _
  let outer : CommSq g U.ι (terminal.from C) (terminal.from _) := ⟨terminalIsTerminal.hom_ext _ _⟩
  have : outer.HasLift := hasLift_of_cells outer (by
    intro d c t s fixed
    have outside : c.simplex ∉ U.obj _ := fun hm ↦ c.notMem ⟨⟨_, hm⟩, rfl⟩
    have notLeft : c.simplex.1 ∉ J.obj _ :=
      fun hm ↦ outside ((Subcomplex.mem_unionProd_iff J B _).mpr (Or.inr hm))
    have surj : Function.Surjective (stdSimplex.asOrderHom c.simplex.2) := by
      by_contra hn
      exact outside ((Subcomplex.mem_unionProd_iff J B _).mpr (Or.inl hn))
    cases d with
    | zero =>
      have := Fintype.card_le_of_surjective _ surj
      simp only [Fintype.card_fin] at this
      omega
    | succ d =>
      let z := c.simplex.1
      let w := vertex d (Fin.last _)
      let k : S _⦋0⦌ := (yonedaEquiv.symm z).app _ w.val
      let e := vertex n (Fin.last _)
      let u : U.toSSet _⦋0⦌ := (Subcomplex.unionProd.ι₁ J B).app _ (k, e)
      have eqv : c.map.app _ w.val = U.ι.app _ u := by
        refine Prod.ext rfl (stdSimplex.obj₀Equiv.injective ?_)
        change (stdSimplex.asOrderHom c.simplex.2) (Fin.last _) = Fin.last _
        obtain ⟨j, hj⟩ := surj (Fin.last _)
        exact le_antisymm (Fin.le_last _) (hj ▸ (stdSimplex.asOrderHom c.simplex.2).monotone (Fin.le_last j))
      apply h d z notLeft d t _ s
      rw [fixed w u eqv]
      have eqg := congrArg (fun f ↦ f.app _ (k, e)) hl
      exact eqg.trans ((Diagram.uncurry_vertex a k e).trans (congrArg ((Diagram.eval C k).app _ ·) hv)))
  refine ⟨⟨{ l := curry outer.lift
             fac_left := ?_
             fac_right := ?_ }⟩⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    exact (Subcomplex.unionProd.ι₁_ι_assoc J B outer.lift).symm.trans
      ((congrArg (Subcomplex.unionProd.ι₁ J B ≫ ·) outer.fac_left).trans hl)
  · apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry]
    exact (Subcomplex.unionProd.ι₂_ι_assoc J B outer.lift).symm.trans
      ((congrArg (Subcomplex.unionProd.ι₂ J B ≫ ·) outer.fac_left).trans hr)

end BoundaryTest

namespace CofiberSquare

private def zeroCorner : span.{u}.toSSet _⦋0⦌ :=
  ⟨(stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1),
    (Subcomplex.mem_unionProd_iff _ _ _).mpr (Or.inr
      ((stdSimplex.obj₀Equiv_symm_mem_face_iff _ _).mpr (Finset.mem_singleton_self _)))⟩

private theorem last_outside_top {d : ℕ} (z : span.{u}.toSSet _⦋d⦌)
    (hz : z ∉ (Subcomplex.range topInSpan).obj _) :
    (yonedaEquiv.symm z).app _ (stdSimplex.obj₀Equiv.symm (Fin.last d)) = zeroCorner := by
  let face := stdSimplex.face.{u} ({0} : Finset (Fin 2))
  have ht : z.val.2 ∉ face.obj _ := by
    intro h
    refine hz ⟨z.val.1, Subtype.ext (Prod.ext rfl (stdSimplex.ext _ _ fun j ↦ ?_))⟩
    exact (Finset.mem_singleton.mp ((stdSimplex.mem_face_iff _ _).mp h j)).symm
  have hl := ((Subcomplex.mem_unionProd_iff _ _ _).mp z.property).resolve_left ht
  have left : z.val.1 (Fin.last _) = 0 := Finset.mem_singleton.mp ((stdSimplex.mem_face_iff _ _).mp hl _)
  have right : z.val.2 (Fin.last _) = 1 := by
    by_contra hn
    have binary (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    have eq0 := (binary (z.val.2 (Fin.last _))).resolve_right hn
    apply ht
    apply (stdSimplex.mem_face_iff _ _).mpr
    intro k
    exact Finset.mem_singleton.mpr (le_antisymm
      (((stdSimplex.monotone_apply _ (Fin.le_last k))).trans_eq eq0) (Fin.zero_le _))
  exact Subtype.ext (Prod.ext (stdSimplex.obj₀Equiv.injective left) (stdSimplex.obj₀Equiv.injective right))

private theorem fills_top {C : SSet.{u}} (v : (Diagram span.toSSet C) _⦋0⦌)
    (hz : BoundaryTest.IsZeroVertex ((Diagram.eval C zeroCorner).app _ v)) :
    BoundaryTest.FillsAt ((pre topInSpan).app C) v (fun n ↦ Fin.last (n + 1)) := by
  let J := Subcomplex.range topInSpan.{u}
  have : Mono topInSpan.{u} := mono_of_mono_fac
    (show topInSpan ≫ (span.ι ≫ fst _ _) = 𝟙 Δ[1] from rfl)
  let e := asIso (Subcomplex.toRange topInSpan.{u})
  let r : Diagram Δ[1] C ≅ Diagram J.toSSet C :=
    { hom := (pre e.inv).app C
      inv := (pre e.hom).app C
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id]; rfl }
  apply BoundaryTest.of_iso (Iso.refl _) r (q := (pre J.ι).app C)
  · change (pre topInSpan).app C ≫ (pre e.inv).app C = 𝟙 _ ≫ (pre J.ι).app C
    rw [Category.id_comp, ← NatTrans.comp_app, ← pre_map]
    have eqj : e.inv ≫ topInSpan = J.ι := by
      change e.inv ≫ (e.hom ≫ J.ι) = _
      rw [e.inv_hom_id_assoc]
    rw [eqj]
  · apply BoundaryTest.final_restriction
    intro d z h
    rw [last_outside_top z h]
    exact hz.2

/-- Higher Algebra, Remark 1.1.1.7. If every coefficient arrow admits a cofiber,
forgetting a cofiber square to its top arrow lifts against every monomorphism. -/
theorem rlp_forget_of_cofibers {C : SSet.{u}}
    (existsCofiber : ∀ f : Δ[1] ⟶ C, ∃ s : SquareShape ⟶ C, SSet.ι₀ ≫ s = f ∧ IsCofiber s) :
    (MorphismProperty.monomorphisms SSet).rlp (forget C) := by
  apply (rlp_forget_iff_spanToArrow C).mpr
  let p := (pre topInSpan).app C
  let P := fun v ↦ v ∈ (completableSpans C).obj (Opposite.op ⦋0⦌)
  have fills (v) (hv : P v) : BoundaryTest.FillsAt p v (fun n ↦ Fin.last (n + 1)) := by
    apply fills_top
    rw [← Diagram.ofMap_vertexMap v] at hv
    obtain ⟨s, hs, hco⟩ := (mem_completableSpans _).mp hv
    rw [← Diagram.ofMap_vertexMap v, Diagram.eval_ofMap, ← hs]
    exact hco.1
  have admits (v : (Diagram Δ[1] C) _⦋0⦌) : VertexSubcomplex.admits p P v := by
    obtain ⟨s, hs, hco⟩ := existsCofiber (Diagram.vertexMap v)
    refine ⟨Diagram.ofMap (span.ι ≫ s), (mem_completableSpans _).mpr ⟨s, rfl, hco⟩, ?_⟩
    change ((pre topInSpan).app C).app _ _ = _
    rw [Diagram.ofMap_precomp, ← Category.assoc, topInSpan_ι, hs, Diagram.ofMap_vertexMap]
  intro L K j hj
  have : Mono j := hj
  constructor
  intro a b sq
  obtain ⟨g, hg, he, hP⟩ := VertexSubcomplex.exists_relative p P _ fills j
    (a ≫ (completableSpans C).ι) b (by simpa only [Category.assoc, spanToArrow] using sq.w)
    (fun x ↦ (a.app _ x).property) (fun x ↦ admits _)
  let l := VertexSubcomplex.lift _ g (fun x ↦ (VertexSubcomplex.mem_zero _ _).mp (hP x))
  refine ⟨⟨{ l := l
             fac_left := ?_
             fac_right := ?_ }⟩⟩
  · apply (cancel_mono (completableSpans C).ι).mp
    exact (Category.assoc _ _ _).trans hg
  · exact he

/-- One coherent choice of cofiber square over every arrow, as in Remark 1.1.1.7. -/
theorem exists_cofiber_section {C : SSet.{u}}
    (existsCofiber : ∀ f : Δ[1] ⟶ C, ∃ s : SquareShape ⟶ C, SSet.ι₀ ≫ s = f ∧ IsCofiber s) :
    ∃ choose : Diagram Δ[1] C ⟶ (Diagram.fullSubcomplex (IsCofiber (C := C))).toSSet,
      choose ≫ forget C = 𝟙 _ := by
  have : HasLiftingProperty (initial.to (Diagram Δ[1] C)) (forget C) :=
    rlp_forget_of_cofibers existsCofiber _ inferInstance
  let sq : CommSq (initial.to _) (initial.to _) (forget C) (𝟙 _) := ⟨initialIsInitial.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- For any simplicial indexing shape, coefficient cofibers give a cofiber in the
diagram category whose evaluation at each vertex is a cofiber of the evaluated arrow. -/
theorem exists_diagram_cofiber {C K : SSet.{u}} [Quasicategory C]
    (existsCofiber : ∀ f : Δ[1] ⟶ C, ∃ s : SquareShape ⟶ C, SSet.ι₀ ≫ s = f ∧ IsCofiber s)
    (f : Δ[1] ⟶ Diagram K C) :
    ∃ s : SquareShape ⟶ Diagram K C, SSet.ι₀ ≫ s = f ∧ IsCofiber s ∧
      ∀ k, IsCofiber (s ≫ Diagram.eval C k) := by
  obtain ⟨s, he, hp⟩ := exists_pointwise (rlp_forget_of_cofibers existsCofiber) f
  exact ⟨s, he, isCofiber_of_evaluations s hp, hp⟩

end CofiberSquare
end HigherAlgebra
