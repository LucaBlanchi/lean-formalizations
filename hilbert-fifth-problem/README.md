# Hilbert's fifth problem

[Hexagon 2612.07413v2](https://hexagonmath.org/abs/2612.07413v2)

[Paper](paper/main.tex) · [Proof guide and scope](COVERAGE.md)

The main target `Gleason.hilbertFifth` constructs a compatible smooth Lie group structure on any Hausdorff topological group with an atlas modelled on a finite real coordinate space. The target `Gleason.hilbertDimension` includes the dimension equality. The proof also gives the Gleason–Yamabe theorem. Several steps use arguments different from the accompanying paper.

With the pinned toolchain in this directory run

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Challenge.lean is the standalone statement with one intentional hole per target. Solution.lean exports the proofs. The audit checks proof declarations and targets against Lean's three standard axioms.

Luca Blanchi directed the project. OpenAI Codex wrote and checked the Lean development. The paper is CC BY 4.0 and the Lean code follows the repository license.
