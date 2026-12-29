# Dual Polynomial Extraction and Exact Composition in Quantum Query Complexity

Lean 4 and Mathlib proofs of Theorems 1–3, Corollary 4 and Propositions 5 and 8 in the real phase-query model. Additional results include the approximate-degree extraction inequality and the sharp worst-case phase cost. The project also proves Theorem 7 on stabilization of the Fourier completely bounded norms and Theorem 11 on vanishing-error separations, with independent proofs of both. It does not cover every auxiliary statement.

- [Statement map and proof differences](COVERAGE.md)
- [Manuscript](paper/main.tex) and [snapshot provenance](paper/snapshot.json)
- [Hexagon preprint](https://hexagonmath.org/abs/2612.03026v1)
- [Challenge](Challenge.lean) and [solution](Solution.lean)

## Reproduction

From this directory, with elan installed, run

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

The pinned toolchain and Mathlib revision appear in lean-toolchain and lakefile.toml. The comparison targets have intentional proof placeholders only in Challenge.lean. Solution.lean and its dependencies are independent of Challenge.lean.

## Provenance

Luca Blanchi directed the project. OpenAI Codex (GPT-6) developed and checked these proofs with Lean 4 and Mathlib. There has been no human mathematical review. Local compilation does not establish Palomar registration. The code is under the repository’s Apache-2.0 licence.
