# Stabilization and the Distribution of Addition Chain Lengths

Lean 4 and Mathlib proofs of the counting estimates, uniform logarithmic asymptotics, typical lengths and counts at exact length in Section 8. This project covers Theorem 8 and Corollary 10, together with the two explicit product constructions in Section 2. The results on unbounded stabilization savings and the fixed-excess limiting laws are outside the verified scope.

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
