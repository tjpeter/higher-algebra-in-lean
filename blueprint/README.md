# Stable diagram categories

## The result available today

Given simplicial sets $K$ and $C$ in the same universe, if $C$ is a quasicategory, then $\operatorname{Fun}(K,C)$ is a quasicategory. Mathlib supplies this instance. The project gives its simplicial internal hom the name `HigherAlgebra.Diagram`. [Kerodon, Tag 0066](https://kerodon.net/tag/0066) · [Pinned Mathlib proof](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Inner/PushoutProduct.lean#L156-L157)

```lean
theorem diagramIsQuasicategory (K C : SSet.{u}) [Quasicategory C] :
    Quasicategory (Diagram K C) :=
  inferInstance
```

| In the declaration | Mathematical reading |
| --- | --- |
| `(K C : SSet.{u})` | Choose two arbitrary simplicial sets in universe $u$. |
| `[Quasicategory C]` | The target $C$ admits fillers for inner horns. |
| `Diagram K C` | The simplicial internal hom. Its vertices are maps $K\to C$. |
| `inferInstance` | Use the proof already in Mathlib. |

The [compiled example](../Examples/Diagrams.lean) specializes $K$ to the inner horn $\Lambda^2_1$. This indexing shape has two composable edges and lacks their composite edge. It tests that the interface accepts shapes more general than quasicategories. CI checks that the Lean excerpt above matches the compiled source. The exact [definition of Diagram](../HigherAlgebra/Diagram.lean) is short enough to inspect alongside the statement. Independent correspondence review is open.

## Evaluation at a vertex

A vertex $x\in K_0$ specifies a simplicial map $\mathrm{ev}_x:\operatorname{Fun}(K,C)\to C$. For a family $F:T\to\operatorname{Fun}(K,C)$ with uncurried map $\widetilde F:K\times T\to C$, evaluating the family restricts $\widetilde F$ along $t\mapsto(x,t)$. This is `Diagram.comp_eval`. For the constant-diagram map the uncurried map is the second projection, so $\mathrm{ev}_x\circ\mathrm{constant}=\mathrm{id}_C$ in every simplicial degree. Lean writes the composite in diagrammatic order as `Diagram.constant K C ≫ Diagram.eval C x`. Both statements hold for arbitrary simplicial sets $K$ and $C$. [Definitions and proofs](../HigherAlgebra/Diagram.lean)

In the clopen example, the object $U^{\mathrm{op}}$ determines a vertex of the nerve of the opposite clopen poset. Evaluating the simplicial map representing a presheaf $P$ at that vertex gives its value $P(U)$. [Compiled example](../Examples/ClopenPresheaves.lean)

## Which cofiber squares does evaluation detect?

A cofiber square extends an arrow $A\to B$ to a pushout square with a zero object in the lower left corner. In Lean a square is one simplicial map $s:\Delta^1\times\Delta^1\to C$. It records the coherence between the two composites. Its top edge runs from $(0,0)$ to $(1,0)$, and its zero corner is $(0,1)$. The span $J$ consists of the top and left edges. The product square is the right cone on $J$ because its underlying poset is obtained from the span poset by adjoining the greatest element $(1,1)$. [HA, Definitions 1.1.1.4 and 1.1.1.6](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=18) · [Lean definition](../HigherAlgebra/CofiberSquare.lean)

For a quasicategory $C$, a square is a pushout if its vertex in $\operatorname{Fun}(\Delta^1\times\Delta^1,C)$ is relatively initial for restriction to $\operatorname{Fun}(J,C)$. This is the colimit dual of the relative-limit criterion, with target the terminal category. Mathlib proves that restriction along the inclusion of $J$ is an inner fibration. Relative initiality therefore has a concrete test. For each $n>0$, a map from $\partial\Delta^n$ whose first vertex is the given square must extend over $\Delta^n$ whenever an extension of its restriction to $J$ is prescribed. Lean uses this test for the pushout and tests both initiality and finality over the terminal category for the zero corner. The finality test uses the last vertex. Independent review of this translation into Lean is open. [Kerodon, Proposition 7.1.6.13](https://kerodon.net/tag/02XB) · [Kerodon, Corollary 7.1.5.17](https://kerodon.net/tag/02WS) · [Compiled corner and inner-fibration checks](../Examples/CofiberSquares.lean)

| Indexing shape | What Lean proves |
| --- | --- |
| Discrete set $I$ in the same universe as $C$ | Evaluation exhibits $\operatorname{Fun}(I,C)$ as the simplicial product $C^I$. A square in that product is a cofiber square if and only if each coordinate is one. Moreover, an arrow admits a cofiber square whenever each coordinate arrow does. This includes infinite sets and the empty set. [Proofs](../HigherAlgebra/DiscreteEvaluation.lean) |
| Arbitrary simplicial set $K$, starting with a span | If each evaluated span in $C$ admits a pushout, there is a pushout in $\operatorname{Fun}(K,C)$ whose evaluations are pushouts. Both input legs are preserved. [Lean theorem](../HigherAlgebra/PointwiseUniversal.lean) · [Kerodon, Corollary 7.1.8.9](https://kerodon.net/tag/02XJ) · [Corollary 7.1.8.15](https://kerodon.net/tag/02XP) |
| Arbitrary simplicial set $K$, starting with an arrow | If each arrow of the coefficient quasicategory $C$ admits a cofiber, then each arrow of $\operatorname{Fun}(K,C)$ admits a cofiber square whose evaluations are cofiber squares. [Lean theorem](../HigherAlgebra/CofiberLifting.lean) |

For discrete $I$, to solve a lifting problem in one coordinate, hold the other coordinates fixed at the specified vertex, solve in the product, and project the filler back. Conversely, a family of coordinate fillers gives a filler in the product. These two constructions prove the equivalence for every boundary in the pushout and zero-object tests. The compiled examples check two coordinates and the empty family. [Lean examples](../Examples/CofiberSquares.lean)

### From a prescribed span to a family of cofibers

Lurie's forgetful map takes a cofiber square to its top arrow. Lean factors it through the full simplicial subset of spans admitting at least one cofiber completion. The first map remembers both legs of the span. It lifts against every monomorphism. To see why, consider a lifting problem for a simplex boundary. In dimension zero the span admits a completion by definition. In positive dimension its first boundary vertex is already a pushout square. Relative initiality fills the simplex over the given family of spans. Every vertex of that filler was on the boundary, so the filler lies in the full subset of cofiber squares. Mathlib's generation theorem passes from boundary inclusions to all monomorphisms. The same argument shows that the full subset of zero objects maps to a point by a trivial Kan fibration whenever a zero object exists. [Lean definitions and proof](../HigherAlgebra/PointwisePushout.lean) · [Kerodon, Corollary 7.1.5.17](https://kerodon.net/tag/02WS)

The second map takes a completable span to its top arrow. In a positive-dimensional boundary problem, the top edge and the family of boundary spans are prescribed. A missing simplex projects onto the entire parameter simplex and to a simplex of the span outside the top edge. Its last vertex therefore lies over the last parameter vertex at the lower-left corner of the span. That corner is a zero object. Its finality fills the boundary. In dimension zero, existence of a cofiber for the given arrow supplies the initial choice. This proves the all-arrows clause of HA Remark 1.1.1.7 and gives a simplicial section choosing cofiber squares. [Lean proof](../HigherAlgebra/CofiberLifting.lean) · [HA, Remark 1.1.1.7](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=19)

### The universal property in the diagram category

Let a square in $\operatorname{Fun}(K,C)$ be a pushout at every vertex of $K$. A lifting problem for its relative initiality becomes an extension over $K\times\Delta^n$ from $K\times\partial\Delta^n$, with $n>0$. The relative skeleton attaches the missing nondegenerate simplices in increasing dimension. The parameter projection of each missing simplex is surjective, so its first vertex lies over $0$. Its image is prescribed by the original boundary family. The relative initiality of the evaluated pushout gives the required filler on that cell. Passing to the colimit of the skeletons gives a filler on the whole prism. The same argument at both endpoints shows that a diagram of zero objects is a zero object. [Cell extension proof](../HigherAlgebra/BoundaryExtension.lean) · [Pointwise universal properties](../HigherAlgebra/PointwiseUniversal.lean) · [Kerodon, Corollaries 7.1.5.17](https://kerodon.net/tag/02WS) [and 7.1.8.15](https://kerodon.net/tag/02XP)

The Lean conclusion for an arrow exhibits one square that is universal in the diagram category and at every vertex. Proving that evaluation preserves every pre-existing cofiber square for general $K$ is a further statement. For colimits the corresponding converse under existence hypotheses appears in HTT Corollary 5.1.2.3. Independent mathematical correspondence review is open. [HTT, Corollary 5.1.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=337)

## First milestone · Higher Algebra, Proposition 1.1.3.1

For every simplicial set $K$ and stable ∞-category $C$, show that $\operatorname{Fun}(K,C)$ is stable. This entry presently has a mathematical statement only. [Lurie, Higher Algebra, p. 30](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=30)

| Prerequisite | What needs to be established |
| --- | --- |
| Stability | Express HA Definition 1.1.1.9 using a zero object, fibers and cofibers for every morphism, and agreement of fiber and cofiber sequences for each triangle. Include the coherent nullhomotopy in the triangle data. [Definition and surrounding conventions](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=18) |
| Pointwise universal properties | Lean detects zero objects, pushouts, and cofiber squares from their evaluations and constructs pointwise cofibers. The dual statements for fibers and the converse for an arbitrary given cofiber square remain open. [Lean universal properties](../HigherAlgebra/PointwiseUniversal.lean) · [HTT, §5.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=336) |
| Assembly | Obtain the zero diagram and the required fibers and cofibers pointwise. For each triangle, apply stability in each value of $C$ and use pointwise detection to pass back to the diagram category. [Higher Algebra, proof of Proposition 1.1.3.1](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=30) |

## Application · cofibers of sheaves on a Stone space

Fix a Stone space $X$, its Boolean algebra of clopens $B$, and a presentable stable ∞-category $E$. For a morphism $f:F\to G$ of $E$-valued sheaves and any clopen $U$, the target comparison is

$$
\operatorname{cofib}(f(U)) \longrightarrow (\operatorname{cofib} f)(U).
$$

The goal is to prove that this canonical map is an equivalence, natural under restriction of clopens. The cofiber on the left is taken in $E$ and the one on the right in sheaves. This is the pointwise computation used after the clopen sheaf characterization in the ρ-periodic Balmer spectrum manuscript.

1. Identify sheaves with the functors $B^{\mathrm{op}}\to E$ carrying disjoint finite clopen decompositions to products. Include the empty decomposition.
2. Use the pointwise cofiber in the ambient diagram category with indexing shape $N(B^{\mathrm{op}})$.
3. Prove that this cofiber is finitely additive. For a finite partition, the product of the values is also their coproduct in $E$, so taking a cofiber commutes with that product. The value on the empty clopen is zero.
4. Use fullness and the cofiber universal property to get the cofiber in the additive subcategory. Transport across the equivalence of step 1.

Step 2 now has a Lean proof for every topological space $X$ and coefficient quasicategory $E$ in the same universe in which each arrow admits a cofiber. Starting with a presheaf arrow, the theorem produces one presheaf cofiber square compatible with all restrictions and exhibiting a cofiber on each clopen. For sheaves, steps 1, 3, and 4 remain open. In particular, proving finite additivity requires comparing the cofiber of a finite product of arrows in $E$ with the product of their cofibers. [Clopen presheaf theorem](../Examples/ClopenPresheaves.lean)
