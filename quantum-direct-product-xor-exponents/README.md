# Direct Product and XOR Exponents in Quantum Query Complexity

Lean 4 and Mathlib proofs of the exact limiting exponents in Theorems 1–3, the inverse search costs, and the existence of a single hard marginal at each query rate. The quantum model uses finite real phase-query circuits. The complementary-layer formula and signed adversary value are verified, as is strict subcritical decay for arbitrary signs in Theorem 4. The estimates at and above the general threshold and the cubic correction remain open here.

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

Luca Blanchi directed the project. OpenAI Codex (GPT-6) developed and checked these proofs with Lean 4 and Mathlib. There has been no human mathematical review. Local compilation does not establish Palomar registration. The code is under the repository’s Apache-2.0 licence.
