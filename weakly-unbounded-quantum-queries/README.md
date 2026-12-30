# Sharp Separations in Weakly Unbounded-Error Query Complexity

Lean 4 and Mathlib proofs of Theorems 1 to 3, including a common family of total functions attaining both sharp constants and the negative answer to Montanaro, Nishimura and Raymond. The proofs cover complex amplitudes, the bit oracle in its answer eigenbasis, and pure and mixed algorithms with explicit address, answer and work registers. They include the finite-dimensional simulation with its exact loss, the fixed-partition obstruction, the uniform finite tradeoffs and the limiting curve for a linear number of free tables.

- [Statement map and proof differences](COVERAGE.md)
- [Manuscript](paper/main.tex) and [snapshot provenance](paper/snapshot.json)
- [Hexagon preprint](https://hexagonmath.org/abs/2612.03050v1)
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
