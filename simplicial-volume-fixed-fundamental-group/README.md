# Bounded real classes outside the span of weakly bounded integral classes

This Lean 4 project proves the second assertion of Theorem 3 of Luca Blanchi’s [Dense Spectra of Simplicial Volume with Fixed Fundamental Group](https://hexagonmath.org/abs/2612.03371v1). See [the source snapshot](paper/main.tex), [statement map](COVERAGE.md) and [proof differences](PROOF-DIFFERENCES.md).

The construction produces a two-generated torsion-free residually finite group. In its ordinary second cohomology with trivial real coefficients, the bounded classes contain a continuum-sized family linearly independent modulo the real span of weakly bounded integral classes. The proof uses a different group from the paper. No result on manifolds or their volumes is claimed here.

## Verify

From this directory with Elan and Git available, run

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Challenge imports Mathlib only. Its named placeholders state the comparison targets. Solution imports Proofs and has no access to Challenge. The audit checks all declarations from the proof tree, allowing only propext, Classical.choice and Quot.sound. These local checks do not replace Linux Comparator or registry review.

## Provenance

OpenAI Codex developed the Lean code under Luca Blanchi’s direction. Lean files are covered by the repository Apache-2.0 licence. The paper is CC BY 4.0. No registry status or external endorsement is claimed.
