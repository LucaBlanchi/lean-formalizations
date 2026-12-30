# The Joint Range of Cheeger Constants and Random Walk Speeds on Cayley Graphs

[Hexagon 2612.03720v1](https://hexagonmath.org/abs/2612.03720v1)

[Paper](paper/main.tex) · [Coverage and proof changes](COVERAGE.md)

The project proves **Theorems 1 and 2**. A single finite symmetric generating set realizes a prescribed pair of normalized edge expansion and simple random walk speed exactly when the pair is the origin or belongs to [0,1) × (0,1). The degree can be prescribed uniformly on compact subsets of the open square once it is sufficiently large. On the vertical axis all speeds in [0,1) are realized by groups of derived length at most five.

The proof also gives nondegenerate intervals in fixed degree four for expansion and fixed degree 237 for speed. The two quotient examples have nonabelian free kernels.

| Target | Content |
| --- | --- |
| `Cheeger.degree_four` | All normalized constants in [1/4, 1/2] in degree four |
| `Cheeger.quantitative` | [1/d, 1−4/d] in every degree d ≥ 6 |
| `Cheeger.compact_intervals` | Every fixed compact subinterval of (0,1) in all sufficiently large degrees |
| `Cheeger.spectrum_iff` | Exact range [0,1) |
| `Cheeger.quotient_cheeger` | Degree four, same Cheeger constant 1/3 and free kernel of rank four |
| `Cheeger.Speed.limit_exists` | Convergence of the expected distance divided by time for every nonempty finite marking |
| `Cheeger.Speed.joint_iff` | Exact range of pairs on one marked group, including the origin |
| `Cheeger.Speed.joint_compact` | Uniform degree threshold for every compact subset of (0,1)² |
| `Cheeger.Speed.vertical_iff` | Zero expansion and every speed in [0,1) with derived length at most five |
| `Cheeger.Speed.vertical_compact` | All sufficiently large degrees on compact speed intervals in (0,1), in that same class |
| `Cheeger.Speed.degree_237` | A nondegenerate closed speed interval in degree 237 |
| `Cheeger.Speed.quotient_speed` | Both groups finitely presented, degree twenty, equal speed 1/2, kernel free of rank six |

Use the pinned toolchain and dependencies. From this directory run

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

The independent statement file Challenge.lean has twelve intentional holes. Solution.lean imports Proofs.lean and supplies the proofs. The audit checks all declarations from the proof modules and Solution against the three standard axioms of Lean.

Luca Blanchi directed the work. OpenAI Codex wrote and checked the Lean development. The stack construction adapts code from the companion project on spectral radii. The paper is CC BY 4.0 and the Lean code follows the repository license.
