# Addition–Multiplication Chains for Integers and Their Squares

[Manuscript](paper/main.tex) · [Hexagon 2612.08738v2](https://hexagonmath.org/abs/2612.08738v2)

This is a partial formalization. It covers the order theorem, the ordinary and stable polynomial criteria, the unbounded savings on seven-bit squares, the recurring gains, unbounded stabilization time, the uniform upper estimate for the length, an explicit lower rate for the maximum one-step gain, a divergent subtraction gap with a lower rate on almost all tower heights, and simulation of signed programs with explicit double-exponential overhead. The pointwise subtraction lower rate at every sufficiently large height remains outside the scope.

[Challenge.lean](Challenge.lean) contains the definitions and thirty comparison statements. [Solution.lean](Solution.lean) proves them from Mathlib and the local [proof modules](Proofs). The solution never imports Challenge. The [statement map](COVERAGE.md) details the correspondence, proof changes and omissions.

## Reproduction

Use the pinned Lean and Mathlib versions from this directory.

    lake exe cache get
    lake build
    lake env lean CheckAxioms.lean

Only the comparison statements in Challenge have intentional proof holes. The target axiom reports should list only propext, Classical.choice and Quot.sound. The separate Linux comparison requires Comparator and bubblewrap. Run ./compare.sh in that environment. No registry check or acceptance is claimed here.

The [snapshot manifest](paper/snapshot.json) identifies the source revision and checksum. The author directed the project. OpenAI Codex wrote the Lean development. No human mathematical review is claimed. Original code is covered by the repository's [Apache-2.0 licence](../LICENSE). The manuscript is separate from the code.
