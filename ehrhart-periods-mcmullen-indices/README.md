# Ehrhart Periods and McMullen Indices of Rational Polytopes

Lean 4 and Mathlib proofs of both directions of Theorem 1, the cap cancellation of Proposition 5, and sharp denominator realization in Corollary 6. The proof covers all dimensions and the centrally symmetric variant. The necessity argument proves McMullen divisibility and equality in codimension one by counting in half-open simplices. The numerical example is outside scope.

- [Statement map and proof differences](COVERAGE.md)
- [Manuscript](paper/main.tex) and [snapshot provenance](paper/snapshot.json)
- [Hexagon preprint](https://hexagonmath.org/abs/2612.03939v2)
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
