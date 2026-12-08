# Contributing

The first milestone welcomes mathematical statement reviews, blueprint proofs, and Lean code. Choose a task below and mention its name in an issue or draft pull request so others can find the work. A blueprint edit is a contribution in its own right.

| Starting task | A reviewable contribution |
| --- | --- |
| Read the diagram statement back into mathematics | Read the [actual declaration](Examples/Diagrams.lean) with someone fluent in Lean. Record the objects, universe, hypotheses, and conclusion independently. Compare that reading with Kerodon Tag 0066. Explain why the inner 2-horn is a valid input. For this task, familiarity with quasicategories is enough to be the mathematical reviewer. |
| Review the cofiber square definition | Read `IsCofiber` and its definitions back into ordinary mathematics. Identify the zero corner, the omitted corner of the span, the boundary dimensions, and the distinguished vertex in each lifting test. Compare your reading with HA 1.1.1.4 and 1.1.1.6 and the two Kerodon criteria cited in the [blueprint](blueprint/README.md#which-cofiber-squares-does-evaluation-detect). Record the comparison or a discrepancy in the draft PR. |
| Work out the pointwise argument | For one map of diagrams, spell out the two indexing shapes in HTT 5.1.2.2, the constant Cartesian fibration, and how existence and detection give the zero object and cofibers. Give the dual argument for fibers. A blueprint PR with precise references completes the task. |
| Prototype fiber sequences | Locate reusable definitions in Mathlib and ∞-Cosmos. Propose a Lean signature for a pointed square exhibiting a fiber and show how a user would state that evaluation preserves it. Include its reading in ordinary mathematics and flag prerequisites. Submit the signature for discussion before building on it. |

## Reviewing correspondence with the source

For a new book result, link the precise reference, the Lean declaration at the proposed revision, and any definitions that affect its meaning. Have a second reader translate the Lean statement back into mathematics. Record universe restrictions, implicit hypotheses, and how the Lean conclusion compares with the source. If the project uses an equivalent definition, link the proof of that equivalence.

Record the names of the mathematical and Lean reviewers with their permission. Track correspondence review separately from whether a proof compiles. Revisit the reading when a statement or one of its defining notions changes.

## Submitting proofs

Use small pull requests. Describe the mathematical change, the results from Mathlib that it reuses, and which blueprint entry it advances. For AI-assisted work, explain what the tool contributed and what you checked yourself. A source citation, an example that tests the quantifiers, and a readable proof make the contribution easier to review.

Run the [build and example checks](README.md#build-and-check). For a completed headline theorem, include an axiom check on the exported declaration covering its transitive dependencies. Keep open goals in the blueprint. Give credit for proof design, implementation, and review in the relevant entry.
