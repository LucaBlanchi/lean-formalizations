# Worst-Case Quantum Query Complexity of Total Boolean Functions at Small Error

[Manuscript](paper/main.tex) · [Hexagon 2612.02306v1](https://hexagonmath.org/abs/2612.02306v1)

Let γ be the fraction of subsets of an n-element set of size greater than q.
A parallel algorithm chooses one batch of q queries, followed by a measurement.
An unrestricted circuit can interleave queries and unitaries. The relaxation
asks only that both output probabilities be sums of squared amplitudes of
degree at most q. The thresholds and errors below take the worst Boolean
function after optimizing for that function, except for the universal model,
where the state preparation is common to all functions.

## Statements

[Challenge.lean](Challenge.lean) gives the finite models and ten statements
using Mathlib alone. Each intentional proof hole marks a comparison target.
[Solution.lean](Solution.lean) imports the proofs separately.

| Source | Target in Quantum | Content |
| --- | --- | --- |
| Theorem 1 | `uniform_threshold` | Theorem 1. Uniformity includes arbitrarily small positive error. |
| Theorem 2, upper bound | `parallel_upper` | Theorem 2. Finite upper bound for simultaneous queries. |
| Theorem 2, maximum | `parallel_limit` | Theorem 2. Worst-function parallel asymptotic. |
| Theorem 2, typical errors | `typical_parallel` | Theorem 2. Typical errors under uniform and worst inputs. |
| Theorem 3 | `sos_duality` | Theorem 3. Attained dual maximum and both finite bounds. |
| Section 3, exact parallel computation | `exact_parallel` | Almost all functions require every bit for exact parallel computation. |
| Section 3, exact sums of squares | `typical_sos` | Both level sets admit exact sums of squares at the stated budget with high probability. |
| Section 2, universal algorithms | `universal_limit` | Universal algorithms have the same leading error as parallel algorithms. |
| Section 1, Fourier dimension | `tail_identity` | The missing fraction of Walsh characters is the binomial tail. |
| Section 2, addressed parities | `separation` | Near-maximal parallel error is compatible with exact adaptive computation at a sublinear budget. |

The tail is strictly positive eventually in the ratio statements. The typical
parallel conclusion concerns the same function for both errors. In the
separation statement the functions may vary with the budget sequence. Zero
belongs to the feasible error set, which requires an actual circuit.
The random SOS budget uses a ceiling and the natural logarithm of 100n.

[STATEMENTS.md](STATEMENTS.md) maps the other results, including the threshold
table, the single missing character, the symmetric example and the quantitative
bounds on the addressed construction. Some proofs differ from the exposition.
In particular, the level-set step for random SOS uses conic duality.
The ten targets are the scope of comparison. The interpretation of the Lean
definitions and the correspondence with the paper require mathematical review.

## Reproduction

Install Git and Elan. From this directory run

~~~sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build
lake env lean Audit.lean
lake env lean Correspondence.lean
~~~

The toolchain is Lean 4.35.0-rc2 with Mathlib at
065356127b1dc0016f66b7283ce0ce2c4055aa55. The Lake build also checks the
statement file. Its ten placeholder warnings are expected. Audit imports
the solution alone with its dependencies, requires all ten targets and
checks the visible AiMath and Quantum declarations against propext,
Classical.choice and Quot.sound. Correspondence checks the names of the
additional results.

On Linux with bubblewrap and user namespaces enabled, run ./compare.sh
for Lake Comparator and the two external checkers. The project directory
within this repository is `quantum-query-bounds`. The configuration is `comparator.json`.

## Provenance

Luca Blanchi directed the project. AI systems developed and reviewed the
mathematics and the formalization. No human has reviewed the mathematics.

This port retains the proof sources from the original archive, adapting module
visibility and direct imports. The extra separation proof derives a zero-error
witness from the original readout. The earlier analysis and port records in
quantum-audit and third-party refer to the original archive, including its
file hashes. See formalization.yaml for revisions and the original repositories.
Third-party licence texts and source notices are retained. The restricted
invertibility source snapshot has the suffix .lean.txt. Kogler's finite
probability modules in vendor retain their 0BSD licence. The original code
in this project is covered by the repository's Apache-2.0 licence.

### Changes to the archived sources

The port gives non-module sources public imports and exposed definitions. For
the imported libraries we retained the original notices and made the following
definitions visible where proofs need to compute with them.

| Library | Definitions |
| --- | --- |
| Exact query composition and symmetric functions | final state, postprocessing, workspace lifts, exact weight, virtual padding |
| Quantum query backend | extended queries and the standard Boolean query |
| Amplitude estimation | conditional states, register reindexing, controlled unitaries, orthogonal projections, the oracle and circuit execution |

The parallel oracle uses explicit Option.casesOn in both modules to avoid
module-dependent names for pattern matching. The circuit proofs use the
public recursion equation for the modular oracle,
the finite sum for Hamming weight and the coordinate rule for product states.
The probability and compression proofs import their Mathlib dependencies
explicitly. No estimate or query budget was changed.

## History

The [original site archive](https://github.com/LucaBlanchi/lucablanchi.it/blob/dfe4b14e3db0980ee98b5e2bc146d114bfcbaf7c/public/ai-math/checks/quantum-query-bounds-lean.zip) preserves the earlier development and its Typst manuscript. To reproduce this version, use the files in this directory and the [bundled manuscript](paper/main.tex). The historical ZIP is not required.
