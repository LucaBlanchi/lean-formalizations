# Counting Integer Matrices with Reducible Characteristic Polynomial

[Manuscript](paper/main.tex) · [Hexagon 2612.02648v1](https://hexagonmath.org/abs/2612.02648v1)

For integral matrices in a box or a Frobenius ball we count reducible characteristic polynomials, with and without linear factors. We also obtain the order of growth and the generic Galois action for prescribed factor degrees. The same leading term counts matrices whose Galois group is smaller than the symmetric group. This project includes the modules of the companion paper on prescribed characteristic polynomials. Section 8 uses its uniform bound. No external version of that project is needed.

## Comparison

[Challenge.lean](Challenge.lean) states the targets using Mathlib alone. [Solution.lean](Solution.lean) proves them independently of Challenge. Ten comparison targets cover the two asymptotics of Theorem 1, Theorem 2, Lemma 4, the ball constant in Theorem 6, uniqueness in Section 7 and the main asymptotic and degree-specific orders in Theorem 8.

| Target in MatrixCounting | Paper | Statement |
| --- | --- | --- |
| `reducible` | Theorem 1 | Leading term, error and exceptions to the linear factor with symmetric complement. |
| `without_integer_root` | Theorem 1 | Removing matrices with an integer eigenvalue. |
| `factor_degrees` | Theorem 2 | Both factorization conventions and the full product Galois action. |
| `pure_powers` | Lemma 4 | Powers of a single irreducible. |
| `quadratic_ball` | Theorem 6 | The Frobenius ball constant for characteristic polynomials factoring over ℚ into two distinct monic irreducibles of degrees 2 and n−2. |
| `unique_line` | Section 7 | A typical reducible matrix has exactly one rational eigenline. |
| `exceptional` | Theorem 8 | The same main term for reducibility and the exceptional Galois count. |
| `quartic` | Theorem 8 | Order of the irreducible contribution in degree four. |
| `cubic` | Theorem 8 | Upper bound in degree three. |
| `higher` | Theorem 8 | Half-power saving up to epsilon in degrees at least five. |

[COVERAGE.md](COVERAGE.md) maps the remaining results to declarations. [PROOF-DIFFERENCES.md](PROOF-DIFFERENCES.md) records where the arguments differ.

## Reproduction

Run these commands in this directory with Elan installed.

~~~sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
~~~

Lean and Mathlib are pinned. The 10 intentional proof holes in Challenge are excluded from the solution. `FullAudit.lean` prints axiom dependencies. `CheckAxioms.lean` checks the imported project declarations and requires every target. The allowed axioms are propext, Classical.choice and Quot.sound.

On Linux with bubblewrap and user namespaces enabled, run `./compare.sh` for Lake Comparator and both external kernels. The configuration is `reducible-integer-matrices/comparator.json` relative to the repository root.

## Provenance

Luca Blanchi directed the research. AI systems developed and reviewed the mathematics and the formalization. No human has reviewed the mathematics. This port makes module boundaries, imports and visibility explicit and separates the comparison statements from their proofs. The project code is licensed under Apache-2.0.

## History

The [original site archive](https://github.com/LucaBlanchi/lucablanchi.it/blob/f37b0385521029e15fbc8e8356efa709004d95bc/public/ai-math/checks/reducible-integer-matrices-lean.zip) preserves the earlier development and its Typst manuscript. To reproduce this version, use the files in this directory and the [bundled manuscript](paper/main.tex). The historical ZIP is not required.
