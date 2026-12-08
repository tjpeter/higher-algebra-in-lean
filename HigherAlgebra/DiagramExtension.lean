module

public import HigherAlgebra.Diagram

/-!
# Coherent extensions of diagrams

The lifting step of Higher Algebra, Remark 1.1.1.7, applied to families.
A subcomplex specifies the allowed extensions of a shape. Its restriction map
is required to be a trivial Kan fibration, expressed by lifting against monomorphisms.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Limits
open scoped Simplicial

namespace HigherAlgebra

universe u

namespace VertexSubcomplex

/-- The full simplicial subset spanned by vertices satisfying `P`. -/
@[expose] def on {X : SSet.{u}} (P : X _⦋0⦌ → Prop) : X.Subcomplex where
  obj n := {σ | ∀ v : n ⟶ Opposite.op ⦋0⦌, P (X.map v σ)}
  map f := by
    intro σ h v
    simpa only [Functor.map_comp, CategoryTheory.comp_apply] using h (f ≫ v)

@[simp] theorem mem_zero {X : SSet.{u}} (P : X _⦋0⦌ → Prop) (v : X _⦋0⦌) :
    v ∈ (on P).obj _ ↔ P v := by
  constructor
  · intro hv
    simpa using hv (𝟙 _)
  · intro hv f
    have : f = 𝟙 _ := Subsingleton.elim _ _
    simpa [this] using hv

/-- Factor a map through a full simplicial subset by checking its vertices. -/
@[expose] def lift {X Y : SSet.{u}} (P : Y _⦋0⦌ → Prop) (f : X ⟶ Y) (h : ∀ x, P (f.app _ x)) :
    X ⟶ (on P).toSSet :=
  SSet.Subcomplex.lift f (by
    rintro n _ ⟨σ, rfl⟩ v
    simpa only [NatTrans.naturality_apply] using h (X.map v σ))

@[reassoc (attr := simp)] theorem lift_ι {X Y : SSet.{u}} (P : Y _⦋0⦌ → Prop)
    (f : X ⟶ Y) (h : ∀ x, P (f.app _ x)) : lift P f h ≫ (on P).ι = f := rfl

end VertexSubcomplex

namespace Diagram

variable {A B C K L : SSet.{u}}

/-- Interchange the parameter and the indexing shape of a diagram. -/
def transpose (F : A ⟶ Diagram K C) : K ⟶ Diagram A C :=
  curry ((β_ A K).hom ≫ uncurry F)

@[simp] theorem transpose_transpose (F : A ⟶ Diagram K C) :
    transpose (transpose F) = F := by
  simp [transpose]

/-- Restriction in one shape becomes precomposition after transposition. -/
theorem transpose_pre (H : K ⟶ Diagram B C) (i : A ⟶ B) :
    transpose (H ≫ (pre i).app C) = i ≫ transpose H := by
  apply uncurry_injective
  unfold transpose
  rw [uncurry_curry, uncurry_pre_app, uncurry_natural_left, uncurry_curry,
    BraidedCategory.braiding_naturality_right_assoc]

/-- The simplicial map represented by a vertex of the diagram category. -/
def vertexMap (v : (Diagram B C) _⦋0⦌) : B ⟶ C :=
  lift (𝟙 B) (SSet.const v) ≫ (ihom.ev B).app C

/-- Regard a map of simplicial sets as a vertex of its diagram category. -/
def ofMap (f : B ⟶ C) : (Diagram B C) _⦋0⦌ :=
  SSet.yonedaEquiv (curry (fst B Δ[0] ≫ f))

/-- Evaluating a diagram vertex reads the represented map at the chosen vertex. -/
theorem eval_ofMap (f : B ⟶ C) (x : B _⦋0⦌) : (eval C x).app _ (ofMap f) = f.app _ x := by
  rw [ofMap, ← SSet.yonedaEquiv_comp, eval_vertex, SSet.yonedaEquiv_const]

/-- At vertices uncurrying agrees with evaluation in the indexing shape. -/
theorem uncurry_vertex (a : A ⟶ Diagram B C) (x : B _⦋0⦌) (t : A _⦋0⦌) :
    (uncurry a).app _ (x, t) = (eval C x).app _ (a.app _ t) := by
  have he := congrArg (fun f ↦ f.app _ t) (comp_eval a x)
  refine (congrArg (fun z ↦ (uncurry a).app _ z) ?_).trans he.symm
  change (x, t) = ((SSet.const (X := A) x).app _ t, t)
  simp

theorem ofMap_postcomp {D : SSet.{u}} (f : B ⟶ C) (g : C ⟶ D) :
    ((ihom B).map g).app _ (ofMap f) = ofMap (f ≫ g) := by
  unfold ofMap
  rw [← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc]

/-- Restricting a diagram vertex precomposes its simplicial map. -/
theorem ofMap_precomp (i : A ⟶ B) (f : B ⟶ C) :
    ((pre i).app C).app _ (ofMap f) = ofMap (i ≫ f) := by
  unfold ofMap
  rw [← SSet.yonedaEquiv_comp]
  congr 1

@[simp] theorem ofMap_vertexMap (v : (Diagram B C) _⦋0⦌) : ofMap (vertexMap v) = v := by
  apply (SSet.yonedaEquiv (n := ⦋0⦌)).symm.injective
  rw [ofMap, Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_zero]
  apply uncurry_injective
  rw [uncurry_curry, vertexMap, uncurry_eq, comp_lift_assoc, SSet.comp_const, Category.comp_id]
  congr 1

@[simp] theorem vertexMap_ofMap (f : B ⟶ C) : vertexMap (ofMap f) = f := by
  let t := SSet.stdSimplex.isTerminalObj₀.from B
  have enc : (SSet.const (X := Δ[0]) (ofMap f)) = curry (fst B Δ[0] ≫ f) :=
    (SSet.yonedaEquiv_symm_zero _).symm.trans (SSet.yonedaEquiv.symm_apply_apply _)
  have hb : (SSet.const (X := B) (ofMap f)) = t ≫ curry (fst B Δ[0] ≫ f) := by
    rw [← enc, SSet.comp_const]
  unfold vertexMap
  rw [hb, ← lift_whiskerLeft_assoc, whiskerLeft_curry_ihom_ev_app, lift_fst_assoc, Category.id_comp]

/-- The full simplicial subset on the diagrams satisfying `P`. A simplex
belongs precisely when every one of its vertices represents such a diagram. -/
@[expose] def fullSubcomplex (P : (B ⟶ C) → Prop) : (Diagram B C).Subcomplex :=
  VertexSubcomplex.on (fun v ↦ P (vertexMap v))

@[simp] theorem mem_fullSubcomplex_zero (P : (B ⟶ C) → Prop) (v : (Diagram B C) _⦋0⦌) :
    v ∈ (fullSubcomplex P).obj _ ↔ P (vertexMap v) :=
  VertexSubcomplex.mem_zero _ v

/-- Evaluation of the transposed family recovers the represented diagram. -/
theorem transpose_eval (H : K ⟶ Diagram B C) (x : K _⦋0⦌) :
    transpose H ≫ eval C x = vertexMap (H.app _ x) := by
  simp [comp_eval, transpose, vertexMap, uncurry_eq]

/-- Restrict the allowed `B`-diagrams along the shape map `i`. -/
@[expose] def restrictExtensions (Q : (Diagram B C).Subcomplex) (i : A ⟶ B) :
    Q.toSSet ⟶ Diagram A C :=
  Q.ι ≫ (pre i).app C

/-- Extend a prescribed family on a subshape `L ↪ K`, keeping its restriction
strictly fixed. The hypothesis on `Q` is the coefficient-level lifting property. -/
theorem exists_relative_extension (Q : (Diagram B C).Subcomplex) (i : A ⟶ B)
    (hQ : (MorphismProperty.monomorphisms SSet).rlp (restrictExtensions Q i))
    (j : L ⟶ K) [Mono j] (H₀ : L ⟶ Q.toSSet) (F : A ⟶ Diagram K C)
    (h : H₀ ≫ restrictExtensions Q i = j ≫ transpose F) :
    ∃ H : K ⟶ Q.toSSet, j ≫ H = H₀ ∧ i ≫ transpose (H ≫ Q.ι) = F := by
  have : HasLiftingProperty j (restrictExtensions Q i) := hQ j inferInstance
  let sq : CommSq H₀ j (restrictExtensions Q i) (transpose F) := ⟨h⟩
  refine ⟨sq.lift, sq.fac_left, ?_⟩
  rw [← transpose_pre, Category.assoc]
  exact (congrArg transpose sq.fac_right).trans (transpose_transpose F)

/-- Every diagram extends coherently. At each vertex the evaluated extension is
represented by a vertex of the specified subcomplex `Q`. -/
theorem exists_pointwise_extension (Q : (Diagram B C).Subcomplex) (i : A ⟶ B)
    (hQ : (MorphismProperty.monomorphisms SSet).rlp (restrictExtensions Q i))
    (F : A ⟶ Diagram K C) :
    ∃ G : B ⟶ Diagram K C, i ≫ G = F ∧
      ∀ x : K _⦋0⦌, ∃ q : Q.toSSet _⦋0⦌, G ≫ eval C x = vertexMap (Q.ι.app _ q) := by
  obtain ⟨H, _, hH⟩ := exists_relative_extension Q i hQ (initial.to K)
    (initial.to _) F (initialIsInitial.hom_ext _ _)
  exact ⟨transpose (H ≫ Q.ι), hH, fun x ↦ ⟨H.app _ x, transpose_eval _ x⟩⟩

/-- If restriction of the full subcomplex of `P`-diagrams is a trivial Kan
fibration, every family has an extension whose evaluations all satisfy `P`. -/
theorem exists_extension_of_vertex_property (P : (B ⟶ C) → Prop) (i : A ⟶ B)
    (hP : (MorphismProperty.monomorphisms SSet).rlp (restrictExtensions (fullSubcomplex P) i))
    (F : A ⟶ Diagram K C) :
    ∃ G : B ⟶ Diagram K C, i ≫ G = F ∧ ∀ x : K _⦋0⦌, P (G ≫ eval C x) := by
  obtain ⟨G, hG, h⟩ := exists_pointwise_extension _ i hP F
  refine ⟨G, hG, fun x ↦ ?_⟩
  obtain ⟨q, hq⟩ := h x
  rw [hq]
  exact (mem_fullSubcomplex_zero P q.val).mp q.property

end Diagram
end HigherAlgebra
