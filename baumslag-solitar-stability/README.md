# Logarithmic Lower Bounds for Permutation Stability of Solvable Baumslag–Solitar Groups

[Hexagon 2612.03020v1](https://hexagonmath.org/abs/2612.03020v1)

[Paper](paper/main.tex) · [Proof guide and scope](COVERAGE.md)

Lean proofs of both main theorems, for either sign of the exponent. The finite construction and upper bound differ from the paper. The project also gives logarithmic lower bounds for arbitrary invertible corrections over any field in normalized rank distance, and arbitrary unitary corrections in normalized Schatten distance for every real p ≥ 1.

With the pinned toolchain in this directory run

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Challenge.lean is the standalone statement with one intentional hole per target. Solution.lean exports the proofs. The audit checks proof declarations and targets against Lean's three standard axioms.

Luca Blanchi directed the project. OpenAI Codex wrote and checked the Lean development. The paper is CC BY 4.0 and the Lean code follows the repository license.
