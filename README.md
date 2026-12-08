# Higher Algebra in Lean

A Lean 4 library for the mathematics of Jacob Lurie's *Higher Algebra*. The first goal is Proposition 1.1.3.1. If $C$ is a stable ∞-category and $K$ is any simplicial set, the diagram category $\operatorname{Fun}(K,C)$ is stable. The first intended application computes cofibers of sheaves on a Stone space by evaluating on clopen subsets. [Higher Algebra, §1.1.3](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=30)

| Result | Current status |
| --- | --- |
| $\operatorname{Fun}(K,C)$ is a quasicategory whenever $C$ is | In Mathlib. The [downstream example](Examples/Diagrams.lean) checks arbitrary $K$ and the inner 2-horn. |
| Evaluating a constant diagram at a vertex gives the identity on $C$ | Proved as an equality of simplicial maps. The [clopen example](Examples/ClopenPresheaves.lean) also computes the value of an arbitrary presheaf at a clopen. |
| Stability of $\operatorname{Fun}(K,C)$ | Blueprint target. The formal statement and proof are open. |
| Pointwise cofibers for sheaves on clopens | Downstream target. The clopen descent and cofiber arguments are outlined in the blueprint. |

The [blueprint and statement reviews](blueprint/README.md) explain the mathematics, match it to Lean, and list the dependencies. A [clopen presheaf example](Examples/ClopenPresheaves.lean) constructs the indexing shape used in the Stone-space application. The [contributor guide](CONTRIBUTING.md) has tasks for mathematicians and Lean contributors.

## Build and check

With [elan](https://lean-lang.org/install/) installed, run these commands from the repository root. The toolchain and Mathlib revision are pinned.

```sh
lake exe cache get Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct \
  Mathlib.AlgebraicTopology.SimplicialSet.Nerve Mathlib.CategoryTheory.Category.Preorder \
  Mathlib.Topology.Sets.Closeds
lake build
lake env lean -DwarningAsError=true Examples/Diagrams.lean
lake env lean -DwarningAsError=true Examples/ClopenPresheaves.lean
```

To use the library in Lean, write `import HigherAlgebra`. The diagram example imports only this public module and checks the axioms of its main declaration. Both example checks are silent on success.

Code and project documentation are distributed under the [Apache 2.0 license](LICENSE).
