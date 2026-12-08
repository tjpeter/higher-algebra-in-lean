module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Diagrams indexed by a simplicial set

We use the simplicial internal hom for Lurie's functor category. Mathlib already
supplies the quasicategory instance when the target is a quasicategory, for
arbitrary indexing simplicial sets (Kerodon, Tag 0066).
-/

public section

open CategoryTheory

namespace HigherAlgebra

universe u

/-- The simplicial set of diagrams of shape `K` in `C`, written Fun(K, C) in
Higher Algebra. An n-simplex is a simplicial map from Δ[n] × K to C. -/
abbrev Diagram (K C : SSet.{u}) : SSet.{u} := (ihom K).obj C

end HigherAlgebra
