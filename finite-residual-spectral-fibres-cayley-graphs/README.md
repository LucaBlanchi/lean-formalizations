# The Finite Residual and the Borel Complexity of Group Classification

[Hexagon 2612.10331v1](https://hexagonmath.org/abs/2612.10331v1)

[Paper](paper/main.tex) · [Proof guide and scope](COVERAGE.md)

The target `FiniteResidual.nikolovSegal` proves both sentences of Corollary 6.2, answering the question of Nikolov and Segal about soluble groups of derived length three.

The witnesses are two-generator residually finite groups indexed by binary sequences. The theorem includes pairwise noncommensurability and continuous group isomorphisms of the Mathlib profinite completions. The witnesses admit a strict two-sided invariant total order and map onto the free metabelian group of rank two with central kernel. The proof uses a different family from the paper.
The target `FiniteResidual.shift_classification` proves the positive construction of Theorem A on the entire free two-generator shift. The centre, second derived group and finite residual coincide and are cyclic of any prescribed even modulus (zero for the infinite cyclic group). The marked map is continuous and injective. It preserves and reflects isomorphism and commensurability in the sense of the orbit formula, with reflection even after adjoining abelian factors. The negative Borel assertions remain outside the project.

Use the pinned toolchain in this directory.

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Challenge.lean is the standalone statement with one intentional hole per target. Solution.lean supplies the proof from Proofs.lean. The audit checks the proof declarations against Lean's three standard axioms.

Luca Blanchi directed the project. OpenAI Codex wrote and checked the Lean development. The paper is CC BY 4.0 and the Lean code follows the repository license.
