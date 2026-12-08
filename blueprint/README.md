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

In the [clopen example](../Examples/ClopenPresheaves.lean), the object $U^{\mathrm{op}}$ determines a vertex of the nerve of the opposite clopen poset. The example applies `Diagram.eval_vertex` to an arbitrary presheaf $P$ and obtains its value $P(U)$. Whether evaluation preserves a cofiber is a separate universal property in the first milestone.

## First milestone · Higher Algebra, Proposition 1.1.3.1

For every simplicial set $K$ and stable ∞-category $C$, show that $\operatorname{Fun}(K,C)$ is stable. This entry presently has a mathematical statement only. [Lurie, Higher Algebra, p. 30](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=30)

| Prerequisite | What needs to be established |
| --- | --- |
| Stability | Express HA Definition 1.1.1.9 using a zero object, fibers and cofibers for every morphism, and agreement of fiber and cofiber sequences for each triangle. Include the coherent nullhomotopy in the triangle data. [Definition and surrounding conventions](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=18) |
| Pointwise universal properties | Show that diagrams admit the required cones and cocones and that evaluation at all vertices detects their universal property. For colimits, HTT Proposition 5.1.2.2 applies to the constant family over the indexing shape, and Corollary 5.1.2.3 states the functor-category case. Dualize for limits. [Higher Topos Theory, §5.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=336) |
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

The [clopen presheaf example](../Examples/ClopenPresheaves.lean) constructs the indexing shape in step 2 and invokes Mathlib to establish that the resulting diagram category is a quasicategory. It takes the space and the simplicial set of coefficients in one universe. Handling a small site and larger coefficients requires making the change of universe explicit. Steps 1 and 3 are additional ingredients for the sheaf application.
