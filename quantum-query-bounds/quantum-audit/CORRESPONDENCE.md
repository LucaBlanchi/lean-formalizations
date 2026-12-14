# Quantum manuscript ↔ Lean statements

## Scope of the additional results

The addressed-parity construction (B12) and the exact random sum-of-squares
result (C8) are both proved, including sampling, hypercontractivity and
noncommutative concentration. No mathematical input remains external.
The existing fourth-moment estimates support an independent proof of Theorem 2.

| ID | Statement | Lean endpoints in AiMath.Quantum | Scope |
| --- | --- | --- | --- |
| B10 | Average and worst parallel error limits | `parallel_spectral_tail_lower`, `parallel_spectral_tail_limit` | With γ tending to zero and q<n eventually, the squared counting norm of K applied to the missing-set indicator is bounded by card(C)·(1−ρ)s² for s tending to zero. This parametrizes τ=o(√δ). A one-sided autocorrelation bound suffices. |
| B11 | Worst-case universal adaptive error is asymptotic to γ/2 | `common_state`, `universal_upper`, `universal_dominates_parallel`, `universalError_ratio_tendsto` | The physical circuit precedes the universal quantifier over functions. The upper bound shares its prepared state. For the lower bound a translated direct sum and controlled instruments give a parallel algorithm for each target with the same error guarantee. |
| C6 | Almost every function needs n parallel queries for zero error | `random_exact_parallel_requires_all`, `random_exact_parallel_feasible` | Apply Theorem 2 at n−1 and use monotonicity. Even the probability of zero infimal error at any smaller budget tends to zero. |
| C7 | Deterministic level-set implication | `level_sos_of_columns`, `level_solve`, `level_sos_of_frame_bound` | For R=I−P with diagonal at most 1/16, a level set carrying at least one quarter of the squared norm of every vector in range R has its indicator in the SOS cone of range P. Apply separately to both sets. C8 proves the probability estimate at the printed budget. |

| B12 | Polynomial-size addressed functions attain both parallel error limits with sublinear exact adaptive cost | `addressed_family_exists`, `addressed_description_bound`, `addressed_queryCost_bound`, `addressed_queryCost_ratio_tendsto`, `addressed_queryCost_log_bound_of_lt` | For every budget sequence q<n eventually with gamma tending to zero, an actual addressed function family attains both optimal physical parallel error ratios. The returned modulus2 readout constructs exact adaptive computation at m+r. Stored tables use at most2n10 bits. The printed O(n log L/L+log n) cost has explicit bound300n log L/L+(20+9/log2)log n+2; its ratio to n tends0, and a logarithmic bound follows when L≥cn. Every sampling, gap and noise hypothesis is discharged. Safe address dimensions handle small n and agree with the printed ceiling eventually. |
| C8 | Almost every Boolean function and its complement are exact SOS at the stated degree budget | `random_exactSOS_probability_tendsto`, `probability_not_exactSOS_random_budget_le`, `missingFraction_randomSOSBudget_le`, `probability_not_exactSOSPair_projection_le`, `signMatrixSum_trace_moment_bound` | No premises. Actual uniform truth-table probability of failure of either real SOS indicator in range(actual cutoff projection) tends0 at ceil(n/2+sqrt(n log(100n)/2)). Finite failure bound≤2(4/25)^n for n>0. All matrix trace inequalities, sign-flip identities, moments, spectral tail and quarter-frame implications are proved. Existing complex/real SOS equivalence identifies the manuscript cone. The deterministic formal proof uses duality in place of the manuscript Neumann series; the probabilistic proof now matches the verified moment argument. |

For C7 the formal proof uses duality. For the projection T supported on the
level set, its diagonal t is at least 3/4 there. Test each dual vector on the
squared columns of T, weighting columns at negative dual coordinates twice
and all others once. At a positive coordinate the resulting sum of squares is
at most 2t−t² ≤ 1. At a negative coordinate it is at least 2t² ≥ 1.
Summing gives a nonnegative pairing with the indicator. Closedness of the
cone then gives membership.

Pinned manuscript fingerprint and full claim inventory: `claims.json`.
The following table concerns exact mathematical correspondence, independently
of the axiom audit. Compilation alone does not establish this correspondence.

| Manuscript claim | Formal endpoint | Scope |
| --- | --- | --- |
| Theorem1 uniform error threshold | `quantumThreshold_uniform` | Every fixed0<ε₀<1/10; existsa>0, eventuallyalln, simultaneouslyforall0<ε≤ε₀; actual physical quantumThreshold; saturated min(n,√(n log(1/ε))) bounds |
| §1 γ²/32≤E(n,q) | `worstQuantumError_ge_binomialTail_sq` | Every natural n,q; actual unitary bit-oracle algorithms with arbitrary finite ancilla, at most q queries and arbitrary complete final binary instrument |
| §1 E(n,q)≤γ | `worstQuantumError_le_binomialTail` | Same physical error, all n,q, including γ=0 |
| Theorem2 finite parallel upper | `theorem2_parallel_upper` | Literal simultaneous bit-query batches; all normalized complex initial states and complete final instruments admitted in the optimum |
| Theorem2 maximum ∼γ/2 | `theorem2_worst_parallel_asymptotic` | Every budget sequence with q(n)<n eventually and its actual fair-binomial tail tending to zero; no parity restriction |
| Theorem2 almost every function | `theorem2_almost_all_parallel_asymptotic` | For every fixed δ>0, the uniform truth-table probability that either actual optimal average-input or worst-input relative error differs from 1 by more than δ tends to zero |
| Theorem3 complex low-degree cone | `fourier_complexSOS_iff` | Exact equivalence of finite sums of complex squared moduli in the actual Walsh span and real projection-range SOS |
| Theorem3 maximum and both bounds | `quantum_theorem_three` | Maximum over Boolean functions of the individual infimum approximation errors; attained normalized dual maximum; both finite tail bounds, including γ=0 |
| §3 matrix dual | `dual_sos_range_iff_posSemidef` | Exact dual of actual SOS range(P); for symmetric P the matrix is P diag(λ) P |
| §3 signing input | `projection_signing_distribution` | Constructed finite sign law on any selected coordinate set of a symmetric constant-diagonal projection; every coordinate residual has second moment ≤γ² |
| §1 binomial estimates / §4 rates | `binomialTail_neg_log_le`, `binomialTail_moderate_deviation`, `binomialTail_large_deviation` | Actual finite fair-binomial law; exact domain restrictions remain in the statements |
| §1 central limit input | `binomial_central_limit`, `binomial_parity_parameter_limit` | Actual floor(n/2+c√n) budgets, c≥0; probability law and normal limit proved |
| §2 auxiliary fourth-moment variance | `quantumKappa_variance` | Actual uniform truth-table distribution, all n, including n=0 |

## Model boundaries

`PhysicalBitCircuit` requires a normalized initial vector, standard bit-oracle
queries and unitary input-independent interleavings. `BitCircuit` permits
arbitrary fixed linear maps only to prove a degree overapproximation. The latter
does not define `quantumError`. Final binary instruments have an exact Gram
completeness identity; the converse factorization of a PSD binary POVM is proved.

`parallelError` and `parallelAverageError` take infima over all finite ancillary
registers. Both canonical/physical directions are proved, not assumed. Algorithms
with errors arbitrarily close to an infimum suffice; no quantum optimizer is
postulated. A finite maximum over Boolean truth tables is represented by `sSup`.

The SOS cone has no bound on its number of squares. Its finite PSD Gram
representation, compact bounded-diagonal slices and closedness are proved.
Real/complex equality and max/inf order are separate proved bridges.

## Scope beyond the main theorems

Theorem1 is fully joined to the actual parity/frame/MSS argument and the
finite-binomial CLT. Its uniform quantifiers and saturation are proved.
Theorem2 and Theorem3 are likewise complete; an independent source review is
in headline-review.md.

The explicit bent algebra and its physical parallel obstruction, exact
one-missing-character SOS value, and moderate parallel/SOS threshold constants
are also checked. The full linear threshold table, its actual inverse rate and saturation are also proved.
The complete one-missing-character proposition is also proved. The endpoint
`worstQuantumError_one_missing_exact` concerns the actual unrestricted maximum
for every n>0. Its universal upper uses `readout_nonNeedle`, a constructive
binary-oracle classification proved here rather than an assumed AGZ theorem.
The exact singleton/cosingleton and bent values, and the simplex POVM, are proved.
Both actual model inclusions SOS≤unrestricted≤parallel are checked separately.

The adaptive half of the bent separation is now unconditional:
`Hamming.hamming_count_fixed_error_cubeRoot` constructs actual counting
programs before the unknown input, with fixed-error query cap
ceil(n/2+C_epsilon*n^(1/3)+B_epsilon) on all branches.
`Hamming.symmetricBent_fixed_error_cubeRoot` applies their zero-query
postprocessing, and `symmetricBent_quantumError_tendsto_zero` joins the result
to the exact rounded budget in the paper. The construction uses the real
one-query matching walk, coherent preparation and capped cleanup; no desired
transport estimate or counting algorithm is assumed. The mathematical
argument is detailed in hamming-source-review.md and hamming-final-assembly.md.

The standalone archive includes exact source hashes and fixed dependencies.
Run setup.sh and verify.sh to compile its proof sources and repeat the axiom
audit. The source correspondence and claim inventory are a separate semantic
audit: compilation alone does not establish that informal/formal statements match.
