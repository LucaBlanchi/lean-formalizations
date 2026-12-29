# Strong siblings among finite p-groups

[Hexagon 2612.03210v1](https://hexagonmath.org/abs/2612.03210v1)

[Paper](paper/main.tex) · [Theorem statements](Challenge.lean) · [Proof guide](COVERAGE.md)

The main theorem and the answer to Eick and Schanze are formalized for every prime. The proof uses length-two Witt vectors and an explicit semilinear action. No classification of finite p-groups is assumed.

With the pinned toolchain in this directory run

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Challenge.lean contains two intentional holes. Solution.lean imports the independent proofs. The audit checks the targets and the StrongSiblings declarations against Lean's three standard axioms.

Luca Blanchi directed the project. OpenAI Codex wrote and checked the Lean development. The paper is CC BY 4.0 and the Lean code follows the repository license.
