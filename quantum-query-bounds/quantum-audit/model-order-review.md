# Independent semantic review: physical model order and singleton optimum

Reviewed without editing the proof sources:

- `QuantumQuerySimplexUnrestricted.lean`
- `QuantumQueryErrorComplement.lean`
- `QuantumQuerySingletonComplement.lean`
- `QuantumQueryBatchSequential.lean`
- `QuantumQueryModelOrder.lean`

I followed their interfaces into the actual target definitions, physical circuits, projection measurement, instrument reindexing/lifting, and simplex effect. This is a semantic source audit, not a second compilation or a fresh proof of every imported lemma.

## Verdict

No incorrect quantifier, reversed infimum/supremum inequality, normalization loss, average/worst-input substitution, or hypothesis assuming the desired result was found in these five modules. Their endpoint statements concern the actual definitions of `quantumError`, `parallelError` and `sosError`.

The scope is narrower than the entire one-missing-character proposition: the modules prove the exact optimum for singletons and cosingletons, and thereby a lower bound for the worst function. They do not prove the matching upper bound for **every** Boolean function. That additional step still needs the exact-query classification or another universal construction. The general simplex upper bound cannot replace it: for balanced classes its error is 1/(2(N−1)), rather than the singleton value 1/(1+(N−1)²).

## Actual optimization problems

`quantumFeasibleErrors n q f` quantifies over a positive finite ancilla size, a query count r≤q, an actual normalized unitary bit-oracle circuit, and a complete binary instrument. The bound is required for every input. Initial states and intervening matrices are independent of the input; the oracle is the only input-dependent circuit operation.

`parallelFeasibleErrors false n q f` likewise uses an arbitrary normalized initial state, finite ancilla, the literal simultaneous bit-query oracle, and a complete binary instrument. Its bound is also pointwise over inputs. Inactive indices implement the at-most-q convention.

`sosFeasibleErrors V f` requires both p and 1−p in the actual finite SOS cone and the pointwise absolute error bound. Although its definition does not separately require a nonnegative error, the absolute-value bound on the inhabited Boolean cube forces this. It is not a uniform-input average relaxation.

For each target f the error is the infimum of its own feasible errors; the worst-function quantity is the supremum of these individual infima. No shared algorithm for all f is required or introduced.

## File-by-file checks

### SimplexUnrestricted

`quantumError_simplex_upper` constructs a valid real effect on the concrete normalized projection columns, then invokes a theorem that builds an actual q-query physical circuit and complete complex instrument. The per-input error bound is supplied for all inputs. It does not merely posit that a low-degree state is physically achievable.

A potentially dangerous point is handled correctly: the simplex columns differ from the physical interrogation columns by an input-dependent full-parity **global phase**. The bridge proves equality of quadratic measurement probabilities using its square-one identity. It does not implement that phase with free gates or assert that the phase-adjusted state itself is a query-free output.

The effect is valid on the whole ambient state space, including the unused complement, rather than only on the simplex span. Positivity of its complement comes from the actual orthogonal cutoff projection. There is no postselection or division by an input-dependent acceptance probability.

For a singleton, complement cardinality N−1 is proved and n>0 ensures N−1≠0. The explicit achievable upper is combined with the previously proved physical singleton lower. Thus the equality is an equality of the actual optimum, with no exact-query classification assumption. The exclusion of n=0 is essential and correct: at n=0 the singleton target is constant and has error zero, whereas the displayed positive formula would not apply.

### ErrorComplement

The construction swaps the two outcome matrices. Their Gram completeness identity remains true by commutativity of addition; the state and query count are unchanged. Both target-label cases are checked. Applying the same swap twice proves equality of feasible sets, hence equality of their infima. This establishes equality of errors, not merely one inequality and not a change of success/error convention.

### SingletonComplement

The cosingleton truth table is identified with the Boolean complement of the singleton truth table, so its exact formula follows from the actual outcome-swap theorem. The worst-function lower uses one concrete singleton as a witness inside `Set.range (quantumError n (n−1))`, with a genuine bounded-above proof before applying the supremum inequality. It does not assert attainment of the worst-function supremum or an all-functions upper bound.

### BatchSequential

The construction retains the **entire old batch basis** as an ancillary label, using a finite equivalence. It does not merge basis states that happen to have the same Fourier frequency, so coherence and arbitrary complex amplitudes are retained.

For each label, the active odd-frequency subset has cardinality at most q. An input-independent schedule queries that subset and pads with inactive indices. The phase-product identity reproduces the original batch phase exactly. Scheduled phase kickback is already realized with canonical bit queries and input-independent unitary routing. The new state is normalized because reindexing preserves the original squared norm and `phaseLift` preserves that norm.

The arbitrary old instrument is reindexed and lifted; completeness holds on the whole new workspace. The theorem preserves **both** outcome probabilities for **every** input, before any target f is introduced. Passing from bit batches to phase batches uses the proved equality of feasible sets, rather than assuming an unavailable oracle.

Consequently every feasible parallel error is genuinely feasible for an unrestricted circuit at the same budget. The infimum inequality has the correct direction: quantumError≤parallelError. Nonempty source feasible sets and bounded-below target sets are explicitly supplied. The argument remains meaningful at n=0 or q=0; the positive original ancilla size guarantees the enlarged ancillary basis is nonempty.

### ModelOrder

Every amplitude after an actual r-query physical circuit has Fourier degree at most r. Applying any final instrument matrix preserves that amplitude space. Squared complex moduli give a finite real SOS representation at cutoff q when r≤q. Using the broader `BitCircuit` only for this algebraic degree argument is legitimate: the original physical circuit still supplies normalization and measurement completeness.

The relaxation chooses p to be the probability of output one. The other actual outcome is exactly 1−p. Positivity and the upper bound p≤1 convert the pointwise physical error into precisely |p−f|; neither output is omitted and no distributional average is substituted.

Thus quantum feasible errors are included in SOS feasible errors and sosError≤quantumError. The two worst-function inequalities then apply their per-function inequalities followed by supremum bounds, preserving the order sup_f inf_algorithm. They do not interchange optimization orders or assume a minimax theorem.

## Nonblocking dependency observation

`QuantumQueryModelOrder` imports `QuantumQueryTheorem2Bounds` to obtain the simple inequality `parallelError_le_worstParallelError`. This brings more of the Main2 graph into an elementary model-inclusion result than mathematically necessary. It is not a semantic weakening or an additional assumption, and no source change is needed for correctness.

## Claims that these modules do not establish

- They do not prove that every SOS pair is a physical quantum algorithm; the inclusion is deliberately one-way.
- They do not classify all functions requiring n exact queries.
- They do not alone prove the exact worst-function error at n−1 queries.
- They do not formalize the separate external Hamming-weight algorithm.

These are boundaries of the statements, not errors hidden inside the five checked endpoints.
