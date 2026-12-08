import HigherAlgebra

/-! Discrete partition cases and the conventions for the cofiber square. -/

open CategoryTheory HigherAlgebra SSet
open scoped Simplicial

namespace HigherAlgebraExamples

universe u

-- Every vertex except the final corner belongs to the span.
example (a b : Fin 2) :
    (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b) ∈ CofiberSquare.span.{u}.obj _ ↔
      a = 0 ∨ b = 0 := by
  let face := (stdSimplex.face.{u} ({0} : Finset (Fin 2))).obj (Opposite.op ⦋0⦌)
  change ((True ∧ stdSimplex.obj₀Equiv.symm b ∈ face) ∨
    (stdSimplex.obj₀Equiv.symm a ∈ face ∧ True)) ↔ _
  simp only [true_and, and_true, face, stdSimplex.obj₀Equiv_symm_mem_face_iff, Finset.mem_singleton]
  exact or_comm

-- The relative initiality criterion applies to restriction from squares to spans.
example (C : SSet.{u}) [Quasicategory C] :
    InnerFibration ((MonoidalClosed.pre CofiberSquare.span.ι).app C) := inferInstance

-- The two cells of a finite partition can be checked independently.
example {C : SSet.{u}} (s : SquareShape ⟶ Diagram (discreteShape (ULift.{u} Bool)) C) :
    CofiberSquare.IsCofiber s ↔
      CofiberSquare.IsCofiber (s ≫ Diagram.eval C (K := discreteShape _) (ULift.up false)) ∧
      CofiberSquare.IsCofiber (s ≫ Diagram.eval C (K := discreteShape _) (ULift.up true)) := by
  rw [CofiberSquare.product_iff _ (Diagram.discreteProduct _ C)]
  exact ⟨fun h ↦ ⟨h ⟨false⟩, h ⟨true⟩⟩, fun ⟨hf, ht⟩ i ↦
    match i with | ⟨false⟩ => hf | ⟨true⟩ => ht⟩

-- The empty partition needs no coefficient-level cofiber assumption.
example {C : SSet.{u}} (f : Δ[1] ⟶ Diagram (discreteShape (ULift.{u} Empty)) C) :
    ∃ s : SquareShape ⟶ _, SSet.ι₀ ≫ s = f ∧ CofiberSquare.IsCofiber s :=
  CofiberSquare.exists_discrete f (fun i ↦ nomatch i.down)

-- A shape with no vertices needs no existence hypothesis on the coefficients.
example {K C : SSet.{u}} [IsEmpty (K _⦋0⦌)] (f : CofiberSquare.span.toSSet ⟶ Diagram K C) :
    ∃ s : SquareShape ⟶ Diagram K C, CofiberSquare.span.ι ≫ s = f ∧
      ∀ x, CofiberSquare.IsPushout (s ≫ Diagram.eval C x) :=
  CofiberSquare.exists_pointwise_pushout f (fun x ↦ isEmptyElim x)

-- Prescribed zero objects on a subshape can be extended while fixing that entire subfamily.
example {K L C : SSet.{u}} (j : L ⟶ K) [Mono j] (z : C _⦋0⦌) (hz : BoundaryTest.IsZeroVertex z)
    (a : L ⟶ (VertexSubcomplex.on (BoundaryTest.IsZeroVertex (D := C))).toSSet) :
    ∃ g : K ⟶ _, j ≫ g = a := by
  have : HasLiftingProperty j (Limits.terminal.from _) :=
    BoundaryTest.rlp_zero_objects ⟨z, hz⟩ j inferInstance
  let sq : CommSq a j (Limits.terminal.from _) (Limits.terminal.from _) :=
    ⟨Limits.terminalIsTerminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- info: 'HigherAlgebra.CofiberSquare.product_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HigherAlgebra.CofiberSquare.product_iff

/-- info: 'HigherAlgebra.CofiberSquare.exists_discrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HigherAlgebra.CofiberSquare.exists_discrete

/-- info: 'HigherAlgebra.CofiberSquare.exists_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HigherAlgebra.CofiberSquare.exists_pointwise

/-- info: 'HigherAlgebra.CofiberSquare.rlp_forget_iff_spanToArrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HigherAlgebra.CofiberSquare.rlp_forget_iff_spanToArrow

/-- info: 'HigherAlgebra.CofiberSquare.exists_pointwise_pushout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HigherAlgebra.CofiberSquare.exists_pointwise_pushout

/-- info: 'HigherAlgebra.CofiberSquare.exists_pointwise_cofiber_of_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HigherAlgebra.CofiberSquare.exists_pointwise_cofiber_of_span

-- The inner horn contains a composable pair without a chosen composite.
-- Pointwise cofibers still satisfy the universal property for this indexing shape.
example {C : SSet.{u}} (s : SquareShape ⟶ Diagram (Λ[2, 1]).toSSet C)
    (h : ∀ k, CofiberSquare.IsCofiber (s ≫ Diagram.eval C k)) : CofiberSquare.IsCofiber s :=
  CofiberSquare.isCofiber_of_evaluations s h

-- The same global test handles the empty family without assumptions on C.
example {K C : SSet.{u}} [IsEmpty (K _⦋0⦌)] (s : SquareShape ⟶ Diagram K C) :
    CofiberSquare.IsCofiber s :=
  CofiberSquare.isCofiber_of_evaluations s (fun k ↦ isEmptyElim k)

/-- info: 'HigherAlgebra.CofiberSquare.rlp_forget_of_cofibers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HigherAlgebra.CofiberSquare.rlp_forget_of_cofibers

/-- info: 'HigherAlgebra.CofiberSquare.isCofiber_of_evaluations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HigherAlgebra.CofiberSquare.isCofiber_of_evaluations

/-- info: 'HigherAlgebra.CofiberSquare.exists_diagram_cofiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HigherAlgebra.CofiberSquare.exists_diagram_cofiber

end HigherAlgebraExamples
