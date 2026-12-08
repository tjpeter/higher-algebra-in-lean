# Higher Algebra in Lean

A Lean 4 library for the mathematics of Jacob Lurie's *Higher Algebra*. The first goal is Proposition 1.1.3.1. If $C$ is a stable ∞-category and $K$ is any simplicial set, the diagram category $\operatorname{Fun}(K,C)$ is stable. The first intended application computes cofibers of sheaves on a Stone space by evaluating on clopen subsets. [Higher Algebra, §1.1.3](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=30)

| Result | Current status |
| --- | --- |
| $\operatorname{Fun}(K,C)$ is a quasicategory whenever $C$ is | In Mathlib. The [downstream example](Examples/Diagrams.lean) checks arbitrary $K$ and the inner 2-horn. |
| Evaluating a constant diagram at a vertex gives the identity on $C$ | Proved as an equality of simplicial maps. The [clopen example](Examples/ClopenPresheaves.lean) also computes the value of an arbitrary presheaf at a clopen. |
| Cofibers in discretely indexed families | Proved. A square in $C^I$ is a cofiber square exactly when its evaluations are. Cofibers for the individual arrows assemble into a cofiber for the family, including the empty family. [Lean proofs](HigherAlgebra/DiscreteEvaluation.lean) |
| Stability of $\operatorname{Fun}(K,C)$ | Blueprint target. The formal statement and proof are open. |
| Pointwise pushouts over arbitrary indexing shapes | If every vertex span admits a pushout, the family extends to one coherent square. It preserves the two prescribed legs and evaluates to a pushout at each vertex. [Lean proofs](HigherAlgebra/PointwisePushout.lean) |
| Pointwise cofibers for sheaves on clopens | Given a presheaf span $B\leftarrow A\to 0$, cofiber completions on its individual clopens suffice to construct a coherent pointwise cofiber square. Starting from an arrow alone still uses the lifting hypothesis of HA Remark 1.1.1.7. Its universal property in presheaves and the passage to sheaves remain open. [Clopen example](Examples/ClopenPresheaves.lean) |

The [blueprint and statement reviews](blueprint/README.md) explain the mathematics, match it to Lean, and list the dependencies. A [clopen presheaf example](Examples/ClopenPresheaves.lean) constructs the indexing shape used in the Stone-space application. The [contributor guide](CONTRIBUTING.md) has tasks for mathematicians and Lean contributors.

## Build and check

With [elan](https://lean-lang.org/install/) installed, run these commands from the repository root. The toolchain and Mathlib revision are pinned.

```sh
lake exe cache get Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct \
  Mathlib.AlgebraicTopology.SimplicialSet.Nerve Mathlib.CategoryTheory.Category.Preorder \
  Mathlib.Topology.Sets.Closeds Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
lake build
lake env lean -DwarningAsError=true Examples/Diagrams.lean
lake env lean -DwarningAsError=true Examples/ClopenPresheaves.lean
lake env lean -DwarningAsError=true Examples/CofiberSquares.lean
```

To use the library in Lean, write `import HigherAlgebra`. The diagram and cofiber examples import this module and audit the axioms of the main declarations. All three example checks are silent on success.

Code and project documentation are distributed under the [Apache 2.0 license](LICENSE).
