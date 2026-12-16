# Counting Integer Matrices with Prescribed Characteristic Polynomial

[Manuscript](paper/main.tex) · [Hexagon 2612.02606v1](https://hexagonmath.org/abs/2612.02606v1)

For a prescribed monic characteristic polynomial we prove a uniform upper bound for the number of integral matrices of bounded height. We refine the estimate by Jordan type and count matrices with repeated eigenvalues and non-diagonalizable matrices. The companion paper on reducibility uses the uniform bound proved here.

## Comparison

[Challenge.lean](Challenge.lean) states the targets using Mathlib alone. [Solution.lean](Solution.lean) proves them independently of Challenge. Four comparison targets cover the uniform upper bound, the refined estimate of Theorem 1, both counts of Corollary 2 and the rational conjugacy class estimate.

| Target in PrescribedCounting | Paper | Statement |
| --- | --- | --- |
| `uniform` | Introduction | Uniform estimate for a monic polynomial of degree n. |
| `columns` | Theorem 1 | Refinement by Jordan columns and order indices. |
| `multiplicities` | Corollary 2 | Counts with repeated eigenvalues and failure of diagonalizability. |
| `conjugacy` | Introduction | Upper bound for a single rational conjugacy class. |

[COVERAGE.md](COVERAGE.md) maps the remaining results to declarations. [PROOF-DIFFERENCES.md](PROOF-DIFFERENCES.md) records where the arguments differ.

## Reproduction

Run these commands in this directory with Elan installed.

~~~sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
~~~

Lean and Mathlib are pinned. The 4 intentional proof holes in Challenge are excluded from the solution. `PrequelAudit.lean` prints axiom dependencies. `CheckAxioms.lean` checks the imported project declarations and requires every target. The allowed axioms are propext, Classical.choice and Quot.sound.

On Linux with bubblewrap and user namespaces enabled, run `./compare.sh` for Lake Comparator and both external kernels. The configuration is `prescribed-characteristic-polynomial/comparator.json` relative to the repository root.

## Provenance

Luca Blanchi directed the research. AI systems developed and reviewed the mathematics and the formalization. No human has reviewed the mathematics. This port makes module boundaries, imports and visibility explicit and separates the comparison statements from their proofs. The project code is licensed under Apache-2.0.

## History

The [original site archive](https://github.com/LucaBlanchi/lucablanchi.it/blob/f37b0385521029e15fbc8e8356efa709004d95bc/public/ai-math/checks/prescribed-characteristic-polynomial-lean.zip) preserves the earlier development and its Typst manuscript. To reproduce this version, use the files in this directory and the [bundled manuscript](paper/main.tex). The historical ZIP is not required.
