# Hilbert's fifth problem

[Hexagon 2612.07413v2](https://hexagonmath.org/abs/2612.07413v2)

[Paper](paper/main.tex) · [Proof guide and scope](COVERAGE.md)

The main target `Gleason.hilbertFifth` constructs a compatible smooth Lie group structure on any Hausdorff topological group with an atlas modelled on a finite real coordinate space. The target `Gleason.hilbertDimension` includes the dimension equality. The project also proves Gleason–Yamabe, constructs Lie group structures for locally compact Hausdorff groups with no small subgroups, and separates points of compact groups by real orthogonal representations. Automatic smoothness of continuous homomorphisms is outside the formalization. Several proofs differ from the paper.

With the pinned toolchain in this directory run

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Challenge.lean is the standalone statement with one intentional hole per target. Solution.lean exports the proofs. The audit checks proof declarations and targets against Lean's three standard axioms.

Luca Blanchi directed the project. OpenAI Codex wrote and checked the Lean development. The paper is CC BY 4.0 and the Lean code follows the repository license.
