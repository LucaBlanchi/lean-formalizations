# Direct Product and XOR Exponents in Quantum Query Complexity

Lean 4 and Mathlib proofs of Theorems 1–5. The 24 comparison targets include exact success and XOR exponents, the hard marginal and inverse costs, explicit complementary-layer prices, all three regimes at the signed adversary threshold and the sharp positive cubic-root correction for complementary layers and full odd majority. The proofs also identify the real and complex formulations of the circuits, the prices and the signed adversary. The auxiliary general state-conversion problem in §2 remains outside scope.

- [Statement map and proof differences](COVERAGE.md)
- [Manuscript](paper/main.tex) and [snapshot provenance](paper/snapshot.json)
- [Hexagon preprint](https://hexagonmath.org/abs/2612.05950v2)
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

Luca Blanchi directed the project. OpenAI Codex (GPT-6) developed and checked these proofs with Lean 4 and Mathlib. The complex circuit conversion adapts the realification argument from the sibling Weakly Unbounded Quantum Queries project under the same licence. The build is independent of that project. There has been no human mathematical review. Local compilation does not establish Palomar registration. The code is under the repository’s Apache-2.0 licence.
