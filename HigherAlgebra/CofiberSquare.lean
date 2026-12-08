module

public import HigherAlgebra.DiagramExtension

/-!
# Coherent families of cofiber squares

We use the boundary-filling criterion for relative initial vertices (Kerodon,
Corollary 7.1.5.17). The colimit version of Proposition 7.1.6.13 identifies a
colimit cone with a vertex initial over restriction to its base.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Limits SSet
open scoped Simplicial

namespace HigherAlgebra

universe u

namespace BoundaryTest

/-- Every vertex of a positive-dimensional standard simplex lies in its boundary. -/
def vertex (n : ℕ) (i : Fin (n + 2)) : (boundary.{u} (n + 1)).toSSet _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩

/-- Fill all positive-dimensional boundary squares over `p` whose specified
vertex maps to `x`. The first and last vertices test relative initiality
and finality respectively when `p` is an inner fibration of quasicategories. -/
def FillsAt {D E : SSet.{u}} (p : D ⟶ E) (x : D _⦋0⦌)
    (index : (n : ℕ) → Fin (n + 2)) : Prop :=
  ∀ (n : ℕ) (a : (boundary (n + 1)).toSSet ⟶ D) (b : Δ[n + 1] ⟶ E)
    (sq : CommSq a (boundary (n + 1)).ι p b), a.app _ (vertex n (index n)) = x → sq.HasLift

/-- A zero vertex passes both the initial and final object tests. -/
def IsZeroVertex {D : SSet.{u}} (x : D _⦋0⦌) : Prop :=
  FillsAt (terminal.from D) x (fun _ ↦ 0) ∧
    FillsAt (terminal.from D) x (fun n ↦ Fin.last (n + 1))

end BoundaryTest

/-- The coherent square with the first coordinate increasing to the right. -/
abbrev SquareShape : SSet.{u} := Δ[1] ⊗ Δ[1]

namespace CofiberSquare

/-- The top and left edges form the span obtained by removing the final corner. -/
def span : SquareShape.{u}.Subcomplex :=
  (stdSimplex.face ({0} : Finset (Fin 2))).unionProd (stdSimplex.face {0})

/-- A square is a pushout when its cone vertex is initial over restriction to
the span. The square is the right cone on the span. -/
def IsPushout {C : SSet.{u}} (s : SquareShape ⟶ C) : Prop :=
  BoundaryTest.FillsAt ((pre span.ι).app C) (Diagram.ofMap s) (fun _ ↦ 0)

/-- Higher Algebra 1.1.1.4 and 1.1.1.6: a pushout square whose lower left
corner is a zero object. The boundary criteria are interpreted in a quasicategory. -/
def IsCofiber {C : SSet.{u}} (s : SquareShape ⟶ C) : Prop :=
  BoundaryTest.IsZeroVertex (s.app _ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)) ∧
    IsPushout s

/-- Forget a cofiber square in the coefficient category to its top arrow. -/
noncomputable def forget (C : SSet.{u}) :
    (Diagram.fullSubcomplex (IsCofiber (C := C))).toSSet ⟶ Diagram Δ[1] C :=
  Diagram.restrictExtensions _ SSet.ι₀

/-- The lifting hypothesis here is exactly the coefficient-level step in
Higher Algebra, Remark 1.1.1.7. It produces a coherent square whose top
edge is the given arrow and whose evaluations are cofiber squares. -/
theorem exists_pointwise {K C : SSet.{u}} [Quasicategory C]
    (h : (MorphismProperty.monomorphisms SSet).rlp (forget C))
    (f : Δ[1] ⟶ Diagram K C) :
    ∃ s : SquareShape ⟶ Diagram K C, SSet.ι₀ ≫ s = f ∧
      ∀ x : K _⦋0⦌, IsCofiber (s ≫ Diagram.eval C x) :=
  Diagram.exists_extension_of_vertex_property IsCofiber SSet.ι₀ h f

end CofiberSquare
end HigherAlgebra
