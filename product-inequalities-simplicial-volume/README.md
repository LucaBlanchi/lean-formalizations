# Product inequalities for real simplicial volume

Lean 4 proofs for the lower estimates in Theorem 1.1 and the full upper bounds in Theorem 1.2 of Luca Blanchi,
[Product Inequalities for Simplicial Volume](https://hexagonmath.org/abs/2612.05965v3).
See [the exact manuscript](paper/main.tex), [provenance](paper/snapshot.json),
[the statement map](COVERAGE.md) and [proof differences](PROOF-DIFFERENCES.md).

For real homology classes in arbitrary topological spaces and all positive
degrees p and q, the signed shuffle cross product satisfies

    ‖a × b‖₁ ≥ k ‖a‖₁ ‖b‖₁,   k = 3/2 for (2,2),   k = 5/3 otherwise.

For q ≥ p the upper coefficient is (p+q choose p) minus the following saving.

| p | Range | Lean | Manuscript |
|---|---|---|---|
| 2 | q ≥ 2 | 3/2 | 1 |
| 3 | q ≥ 3 | 1 | 1/2 |
| 4 | q ≥ 5 | 1/48 | 1/48 |

The first two rows strengthen the estimates stated in Theorem 1.2.
They use a different local argument. In bidegree (2,2), the coefficient
from this argument is 9/2, far above the sharp 3/2 upper coefficient
known from Heuer and Löh. See [proof differences](PROOF-DIFFERENCES.md)
for the signed gluing construction and the finite identities.

The proof also establishes sharpness of the alternating product bound on
one simplex in all bidegrees (2,q) with q ≥ 2. Global equality in bidegree
(2,2) is reduced to an upper estimate on finite lists of signed triangles
with oppositely paired edges. The decomposition is exact, with no rational
approximation error. The geometric estimate on such lists (via the surface
product formula in the paper) is still external.
The proof also establishes Proposition 4.1 on cup squares in bounded
cohomology, together with a sharp example on a single simplex.
Proposition 4.2 on products of arbitrarily many two-classes and its
homological consequence follow from an independent exterior norm estimate
proved using creation and contraction operators on alternating arrays.

## Build and audit

From this directory with elan installed, run

    lake exe cache get
    lake build
    lake env lean CheckAxioms.lean

The toolchain and Mathlib dependency are pinned. The check scans all
declarations originating in Solution and Proofs, including generated ones.
Only propext, Classical.choice and Quot.sound are permitted. Challenge
contains one intentional proof placeholder for each comparison target.
Solution imports the proof tree only. The local audit does not replace
running Comparator on Linux against the exact repository revision.

## Provenance and review

Luca Blanchi directed the project. OpenAI Codex (GPT-6) wrote and checked
the Lean development. The topology and homology model, the finite estimates
and the passage between them are proved within this project, using Mathlib.
The sixteen trees in the last upper estimate are those of the article. The identities are verified in Lean, with no external solver or files needed at build time.
The finite chains and the double-face cancellation use local adaptations
of the corresponding files from the same author's concurrent zero-seminorm
formalization. No other formalization is imported. The workflow draws on
the Palomar template. See formalization.yaml for metadata.

The Lean files are under the repository Apache-2.0 licence. The included
paper is under CC BY 4.0. No human mathematical review or registry
acceptance is claimed.
