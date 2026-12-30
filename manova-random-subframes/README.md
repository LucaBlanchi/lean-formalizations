# Optimality and Rigidity of the MANOVA Law for Random Subframes

The Lean 4 targets cover all nine numbered results of the [manuscript](paper/main.tex), including the uniform first correction for equiangular tight frames in both sampling models. The proof constructs a continuous family of frames of order 42·2^l and proves exact agreement with the reference mean on an open interval for each fixed-size statistic.

The project also gives explicit real Fourier witnesses, a two-level counterexample for random-power error, and both sides of the statistical restricted isometry threshold. The manuscript’s Legendre frames have finite error bounds in terms of the prime gap. A separate binary construction attains an O(n^(-1/2)) gap using matrices with fast products. The [statement map](COVERAGE.md) details the different arguments and the limits of these claims.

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
