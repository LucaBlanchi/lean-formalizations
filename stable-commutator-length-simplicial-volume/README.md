# Diagonal amalgamation and lattice interpolation

Selected results from [Universal Groups for Stable Commutator Length and Simplicial Volume](https://hexagonmath.org/abs/2612.07318v3). The group part formalizes the two-vertex extension and diagonal construction with explicit inputs. The geometric part constructs seminorms on a five-dimensional space realizing prescribed sequences on lattice points.

A separate construction realizes countable families of seminorms as stable commutator lengths in two-generator groups, without the finite presentation or computability conclusion of Theorem B.

For exact hypotheses and omissions see [COVERAGE.md](COVERAGE.md). The [paper](paper/main.tex) and [snapshot](paper/snapshot.json) fix the source version.

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Challenge.lean is the standalone statement file. Its eleven intentional holes are the comparison targets. Solution.lean exports their proofs. CheckAxioms.lean audits all declarations from Solution and Proofs, including generated ones.
