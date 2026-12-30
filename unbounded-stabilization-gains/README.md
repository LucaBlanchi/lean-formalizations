# Stabilization and the Distribution of Addition Chain Lengths

Theorem 1 is proved in Lean 4 and Mathlib. Every positive stabilization gain occurs at an odd number, and the maximum gain up to X grows at least as fast as log log X. The proof gives explicit constants. The [path argument](Proofs/Gains/Charge.lean) avoids the finite enumeration in the manuscript.

Theorem 2 and its matching upper bound are also proved. For every sufficiently large fixed stable excess d, the construction gives at least a constant times N^(d−1) odd examples on each sufficiently large shell N. A positive fraction of d as a gain persists until almost N doublings, and the first minimizing shift is strictly below N.

This project also covers Theorem 8, uniform logarithmic asymptotics, Corollary 10 and the two explicit product constructions in Section 2. Fixed-excess limiting laws remain outside the verified scope.

- [Statement map and proof differences](COVERAGE.md)
- [Manuscript](paper/main.tex) and [snapshot provenance](paper/snapshot.json)
- [Hexagon preprint](https://hexagonmath.org/abs/2612.08720v1)
- [Challenge](Challenge.lean) and [solution](Solution.lean)

## Reproduction

From this directory, with elan installed, run

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

The pinned toolchain and Mathlib revision appear in lean-toolchain and lakefile.toml. The comparison targets have intentional proof placeholders only in Challenge.lean. Solution.lean and its dependencies are independent of Challenge.lean. The Python verifier for the finite calculation in another section of the paper is not needed here.

## Provenance

Luca Blanchi directed the project. OpenAI Codex (GPT-6) developed and checked these proofs with Lean 4 and Mathlib. There has been no human mathematical review. Local compilation does not establish Palomar registration. The code is under the repository’s Apache-2.0 licence.
