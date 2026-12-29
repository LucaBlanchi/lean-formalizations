# Self-Similarity and Order Types of Addition Chain Defects

[Manuscript](paper/main.tex) · [Hexagon 2612.03038v1](https://hexagonmath.org/abs/2612.03038v1)

The formalization covers all four numbered statements, the iterated derived sets and the global order type. For ordinary and star chains the limit points of the defects are the closure translated by one. For every admissible length function the defects through an integer k, with or without the stability condition, have order type ω^k.

[Challenge.lean](Challenge.lean) contains the definitions and seven comparison statements. [Solution.lean](Solution.lean) proves them from Mathlib and the local [proof modules](Proofs). The solution never imports Challenge. The compact-set reformulation and the formula for ordinal enumeration starting at one are omitted. See the [statement map](COVERAGE.md) for proof differences.

## Reproduction

Use the pinned Lean and Mathlib versions from this directory.

    lake exe cache get
    lake build
    lake env lean CheckAxioms.lean

Only the comparison statements in Challenge have intentional proof holes. The target axiom reports should list only propext, Classical.choice and Quot.sound. The separate Linux comparison requires Comparator and bubblewrap. Run ./compare.sh in that environment. No registry check or acceptance is claimed here.

The [snapshot manifest](paper/snapshot.json) identifies the source revision and checksum. The author directed the project. OpenAI Codex wrote the Lean development. No human mathematical review is claimed. Original code is covered by the repository's [Apache-2.0 licence](../LICENSE). The manuscript is separate from the code.
