# Finite Homomorphism Tests for Group Extensions and Subgroup Profiles of p-Groups

[Hexagon 2612.03179v2](https://hexagonmath.org/abs/2612.03179v2)

[Paper](paper/main.tex) · [Proof guide and scope](COVERAGE.md)

Lean proofs of both bounds in Corollary 3 and of a relation-preserving bijection of all ordered tuples. The witnesses have the exact orders and arities in the paper. Neither the full sibling theorem nor the representation-type criterion is assumed or proved.

With the pinned toolchain in this directory run

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Challenge.lean is the standalone statement with one intentional hole per target. Solution.lean exports the proofs. The audit checks proof declarations and targets against Lean's three standard axioms.

Luca Blanchi directed the project. OpenAI Codex wrote and checked the Lean development. The paper is CC BY 4.0 and the Lean code follows the repository license.
