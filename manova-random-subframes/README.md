# Optimality and Rigidity of the MANOVA Law for Random Subframes

Lean 4 proofs for independent and fixed-size sampling. The targets cover the two one-sided bounds of Theorem 1, all moment estimates and sharpness in Theorem 2, and the singular-value estimate of Lemma 3. The algebraic specification is derived from the density and atoms in §1. Both sides of the comparison with the full defect hold uniformly on compact parameter sets, for both gaps. The fixed-size comparison has an explicit additive error. A real frame simultaneously attains order 1/n for the two gaps. For iid nonnegative powers the results also include the capacity inequality, rigidity uniformly on compact intervals of aspect ratios and the mean square error inequality for tight frames.

- [Statement map and proof differences](COVERAGE.md)
- [Manuscript](paper/main.tex) and [snapshot provenance](paper/snapshot.json)
- [Hexagon preprint](https://hexagonmath.org/abs/2612.09655v1)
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
