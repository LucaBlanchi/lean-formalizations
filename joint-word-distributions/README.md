# Word probabilities on finite groups

[Hexagon 2612.03211v2](https://hexagonmath.org/abs/2612.03211v2)

This Lean project proves Theorem A of [Word Probabilities and Joint Distributions on Finite Groups](https://hexagonmath.org/2612.03211v2), its finite bound on the number of variables and the group recognition corollary. It gives a different proof using normal subgroup averages. It also proves the strict hierarchy in Corollary 1 by an explicit construction of binary groups of order 2^(4r+5), with a separating system on r+2 variables. Theorem B on full two-word distributions is outside the scope.

With the pinned toolchain and Mathlib, run these commands from this directory.

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

[Challenge](Challenge.lean) defines the terms and statements independently with intentional holes. [Solution](Solution.lean) imports the proofs. The [coverage map](COVERAGE.md) explains how the argument differs from the [source](paper/main.tex) identified by the [snapshot](paper/snapshot.json).
