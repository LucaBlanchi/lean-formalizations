# The Joint Range of Cheeger Constants and Random Walk Speeds on Cayley Graphs

[Hexagon 2612.03720v1](https://hexagonmath.org/abs/2612.03720v1)

[Paper](paper/main.tex) · [Coverage and proof changes](COVERAGE.md)

This project proves the entire **individual Cheeger spectrum** and **both quotients in Theorem 2**. It does not formalize the prescription of the two invariants together.

| Target | Content |
| --- | --- |
| `Cheeger.degree_four` | All normalized constants in [1/4, 1/2] in degree four |
| `Cheeger.quantitative` | [1/d, 1−4/d] in every degree d ≥ 6 |
| `Cheeger.compact_intervals` | Every fixed compact subinterval of (0,1) in all sufficiently large degrees |
| `Cheeger.spectrum_iff` | Exact range [0,1) |
| `Cheeger.quotient_cheeger` | Degree four, same Cheeger constant 1/3 and free kernel of rank four |
| `Cheeger.Speed.quotient_speed` | Both groups finitely presented, degree twenty, equal speed 1/2, kernel free of rank six |

Use the pinned toolchain and dependencies. From this directory run

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

The independent statement file Challenge.lean has six intentional holes. Solution.lean imports Proofs.lean and supplies the proofs. The audit checks all declarations from the proof modules and Solution against the three standard axioms of Lean.

Luca Blanchi directed the work. OpenAI Codex wrote and checked the Lean development. The stack construction adapts code from the companion project on spectral radii. The paper is CC BY 4.0 and the Lean code follows the repository license.
