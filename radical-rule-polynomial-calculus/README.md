# The sharp degree bound for eliminating the radical rule

This project proves Theorems 1 and 4, the degree assertions of Theorem 2, the square-zero bounds and the additive degree cost per radical step of [Sharp Degree Bounds for Eliminating the Radical Rule in Polynomial Calculus](https://hexagonmath.org/abs/2612.03018v1). The positive characteristic argument includes arbitrary coefficient fields. The [coverage map](COVERAGE.md) details the alternative proof and the parts of the paper outside the scope.

Run from this directory using the pinned toolchain and Mathlib.

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

[Challenge](Challenge.lean) contains ten statement specifications with deliberate holes. [Solution](Solution.lean) imports the proofs without importing the challenge. [CheckAxioms](CheckAxioms.lean) checks every declaration in the solution and proof modules against the standard Lean axiom list. The [manuscript](paper/main.tex) and [snapshot](paper/snapshot.json) identify the source.
