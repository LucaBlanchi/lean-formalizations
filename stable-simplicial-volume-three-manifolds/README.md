# Non-Archimedean volume and towers

Lean 4 proofs accompanying Luca Blanchi’s [Non-Archimedean Simplicial Volume of Three-Manifolds and Approximation in Towers](https://hexagonmath.org/abs/2612.05953v1). The frozen source is in [paper/main.tex](paper/main.tex).

The complete parts include the Klein ball contraction with cusp topology, the finite-action tower construction and the simultaneous mod-p support estimate. The local counting proof transports integral orientation cocycles through the projected prisms from a relative chain representative. Statements concerning manifolds are reductions with explicit geometric and cohomological inputs. See [COVERAGE.md](COVERAGE.md) and [PROOF-DIFFERENCES.md](PROOF-DIFFERENCES.md) before interpreting the claims.

## Verify

From this directory with Elan and Git available, run

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Challenge imports Mathlib only. Its named placeholders state the comparison targets. Solution imports Proofs and has no access to Challenge. The audit checks all declarations from the proof tree, allowing only propext, Classical.choice and Quot.sound. The local audit does not replace Linux Comparator or registry review.

## Provenance

The Lean code was produced using OpenAI Codex under Luca Blanchi's direction. The determinant modules reuse and adapt code from the local arithmetic simplicial-volume development, and the simplicial identities derive from the local cap-product development by the same author. This project has no dependency on those working directories. All Lean files are covered by the repository Apache-2.0 licence. The paper is CC BY 4.0. No registry status or external endorsement is claimed.
