# Quantum: mathematical verification

Theorems 1–3, the threshold table, the physical model hierarchy, the
complete one-missing-character proposition, and both halves of the explicit
bent-function separation have Lean proofs in this supplement. The adaptive
half includes an actual Hamming-weight counting algorithm; it does not
assume the cited algorithm as an external input.

The claim is correspondence of mathematical statements and hypotheses,
not literal transcription of every prose proof step. Some formal proofs use
different arguments. Bibliographic history and originality are not certified
by Lean.

The pinned [manuscript](https://github.com/LucaBlanchi/lucablanchi.it/blob/dfe4b14e3db0980ee98b5e2bc146d114bfcbaf7c/src/content/ai-math/quantum-query-bounds.typ)
is identified in coverage.json by the original archive filename and SHA-256.
The target list and build instructions are in [README.md](README.md).

## Scope of the additional results

The addressed-parity construction (B12) and the exact random sum-of-squares
result (C8) are both proved, including sampling, hypercontractivity and
noncommutative concentration. 


| ID | Statement | Lean endpoints in AiMath.Quantum | Scope |
| --- | --- | --- | --- |
| B10 | Average and worst parallel error limits | `parallel_spectral_tail_lower`, `parallel_spectral_tail_limit` | With γ tending to zero and q<n eventually, the squared counting norm of K applied to the missing-set indicator is bounded by card(C)·(1−ρ)s² for s tending to zero. This parametrizes τ=o(√δ). A one-sided autocorrelation bound suffices. |
| B11 | Worst-case universal adaptive error is asymptotic to γ/2 | `common_state`, `universal_upper`, `universal_dominates_parallel`, `universalError_ratio_tendsto` | The physical circuit precedes the universal quantifier over functions. The upper bound shares its prepared state. For the lower bound a translated direct sum and controlled instruments give a parallel algorithm for each target with the same error guarantee. |
| C6 | Almost every function needs n parallel queries for zero error | `random_exact_parallel_requires_all`, `random_exact_parallel_feasible` | Apply Theorem 2 at n−1 and use monotonicity. Even the probability of zero infimal error at any smaller budget tends to zero. |
| C7 | Deterministic level-set implication | `level_sos_of_columns`, `level_solve`, `level_sos_of_frame_bound` | For R=I−P with diagonal at most 1/16, a level set carrying at least one quarter of the squared norm of every vector in range R has its indicator in the SOS cone of range P. Apply separately to both sets. C8 proves the probability estimate at the printed budget. |
| B12 | Polynomial-size addressed functions attain both parallel error limits with sublinear exact adaptive cost | `addressed_family_exists`, `addressed_description_bound`, `addressed_queryCost_bound`, `addressed_queryCost_ratio_tendsto`, `addressed_queryCost_log_bound_of_lt` | For every budget sequence q<n eventually with gamma tending to zero, an actual addressed function family attains both optimal physical parallel error ratios. The returned modulus-two readout constructs exact adaptive computation at m+r. Stored tables use at most 2n¹⁰ bits. The printed O(n log L/L+log n) cost has explicit bound 300n log L/L+(20+9/log2)log n+2; its ratio to n tends to zero, and a logarithmic bound follows when L≥cn. Every sampling, gap and noise hypothesis is discharged. Safe address dimensions handle small n and agree with the printed ceiling eventually. |
| C8 | Almost every Boolean function and its complement are exact SOS at the stated degree budget | `random_exactSOS_probability_tendsto`, `probability_not_exactSOS_random_budget_le`, `missingFraction_randomSOSBudget_le`, `probability_not_exactSOSPair_projection_le`, `signMatrixSum_trace_moment_bound` | No premises. Actual uniform truth-table probability of failure of either real SOS indicator in range(actual cutoff projection) tends to zero at ceil(n/2+sqrt(n log(100n)/2)). Finite failure bound≤2(4/25)^n for n>0. All matrix trace inequalities, sign-flip identities, moments, spectral tail and quarter-frame implications are proved. Existing complex/real SOS equivalence identifies the manuscript cone. The deterministic formal proof uses duality in place of the manuscript Neumann series; the probabilistic proof now matches the verified moment argument. |

For C7 the formal proof uses duality. For the projection T supported on the
level set, its diagonal t is at least 3/4 there. Test each dual vector on the
squared columns of T, weighting columns at negative dual coordinates twice
and all others once. At a positive coordinate the resulting sum of squares is
at most 2t−t² ≤ 1. At a negative coordinate it is at least 2t² ≥ 1.
Summing gives a nonnegative pairing with the indicator. Closedness of the
cone then gives membership.

## Main theorem entry points

Names below are in namespace `AiMath.Quantum`, except where the `Hamming`
subnamespace is written explicitly.

| Manuscript assertion | Proved theorem |
| --- | --- |
| Theorem 1, unrestricted threshold uniformly in the error | `quantumThreshold_uniform` |
| Theorem 2, universal parallel upper | `theorem2_parallel_upper` |
| Theorem 2, worst-function asymptotic | `theorem2_worst_parallel_asymptotic` |
| Theorem 2, almost all functions, average and worst input | `theorem2_almost_all_parallel_asymptotic` |
| Theorem 3, SOS maximum, attained dual formula and bounds | `quantum_theorem_three` |
| Complex low-degree squares and the real projection cone | `fourier_complexSOS_iff` |
| Unrestricted maximum at n−1 queries, n>0 | `worstQuantumError_one_missing_exact` |
| Exact parallel error for bent functions at n−1 queries | `parallelError_bent_exact_one_missing` |
| Actual Hamming-weight recovery at fixed error | `Hamming.hamming_count_fixed_error_cubeRoot` |
| Unconditional adaptive upper for the explicit bent function | `Hamming.symmetricBent_fixed_error_cubeRoot` |
| Adaptive error tends to zero at the displayed separation budget | `symmetricBent_quantumError_tendsto_zero` |

These are statements about the actual physical query model and optimization
problems. No unproved partition, signing, restricted-invertibility or
exact-query classification theorem is an additional hypothesis. The
constructive binary-oracle classification is `readout_nonNeedle`.

## Intermediate estimates

The first proof group covers physical Fourier degree, the compression
inequality, restricted invertibility with the required constants, complete
interrogation, the parity frame, MSS, finite-binomial estimates and the CLT.
Together these prove the saturated threshold uniformly in the small error.

The parallel group covers both physical/canonical model directions, optimal
complete measurements, weighted trace inequalities, block spectral identities,
weight perturbation, autocorrelation concentration, and exact fourth-moment
expectation and variance. The simplex and bent constructions include their
actual physical measurements, not merely algebraic probability formulas.

The SOS group proves the genuine complex cone's Gram representation,
closedness, bipolar/minimax formula and dual attainment. A constructed
Gram–Schmidt Walk sign distribution supplies the upper bound. Separate
finite-law deviation and threshold-inversion results supply every table entry.

The following quantities use the manuscript's notation N=2ⁿ, α=1−γ and
γ=Pr[Bin(n,1/2)>q]. In particular the formal statements include:

- γ²/32≤E(n,q)≤γ.
- E_parallel(n,q)≤min(1/2,γ/(2α)), and the relative γ/2 asymptotics along
  every budget sequence with q<n eventually and γ→0.
- Eκ=3−2/N and Varκ=24N(N−1)(N−2)/N⁴.
- The exact SOS dual formula, with γ²/32≤E_SOS≤min(1/2,γ²/(γ²+α²)).
- E(n,n−1)=E_SOS(n,n−1)=1/(1+(N−1)²) for n>0, and the exact bent parallel
  value 1/(2(N+1)).
- Moderate parallel/SOS threshold constants 1/√2 and 1/2; unrestricted
  subsequential limits lie in [1/2,1/√2]. The corresponding linear-rate
  limits use the actual inverse of I, extended at saturation.

## Detailed statement correspondence

The stable identifiers match `coverage.json`. The table distinguishes a
formal statement from the manuscript assertion it supports. A7 now has an
unconditional endpoint; its older conditional asymptotic lemma remains a
useful generic consequence.
The exact parameter conditions remain part of each Lean theorem.

| ID and manuscript location | Formal evidence | Statement and coverage |
| --- | --- | --- |
| Q1 — §1 Theorem 1 | `quantumThreshold_fixed_lower`, `quantumThreshold_uniform` | Uniformly for every 0<ε≤ε₀ with any fixed 0<ε₀<1/10; saturation at n is included. |
| Q2 — §2 Theorem 2 | `theorem2_parallel_upper`, `theorem2_worst_parallel_asymptotic`, `theorem2_almost_all_parallel_asymptotic` | Finite universal upper bound, worst-function ratio limit, and almost-all average/worst-input limits on the physical parallel model. |
| Q3 — §3 Theorem 3 | `quantum_theorem_three`, `fourier_complexSOS_iff` | Exact attained dual maximum and both finite bounds for the complex low-degree SOS cone, including γ=0. |
| A1 — §1 paragraph2 | `PhysicalBitCircuit.lowDegree`, `BitCircuit.acceptance_sos` | Every measured amplitude of an actual normalized bit-query circuit belongs to the degree-≤q complex Walsh space. |
| A2 — §1 compression | `quantumError_compression_norm` | The literal principal-submatrix operator norm gives the displayed rational lower bound on physical error. |
| A3 — §1 tail bounds lower | `worstQuantumError_ge_binomialTail_sq` | γ²/32≤E(n,q), including the singleton case when the complement rank is below four. |
| A4 — §1 tail bounds upper | `quantumError_le_binomialTail`, `worstQuantumError_le_binomialTail`, `worstQuantumError_full` | Actual normalized interrogation and complete measurement give E(n,q)≤γ; q=n gives exact recovery. |
| A5 — §1 parity restriction | `worstQuantumError_parity_lower` | Explicit complementary-character frame, orthonormal factorization, proved MSS partition, and physical compression. |
| A6 — §1 parity restriction | `quantumThreshold_fixed_lower` | The finite-binomial CLT gives a positive √n excess for every fixed ε₀<1/10. |
| C1 — §1 proof of Theorem1 | `binomialTail_chernoff`, `binomialTail_hoeffding` | The literal fair-binomial tail satisfies the KL Chernoff and quadratic Hoeffding bounds. |
| C2 — §1 proof of Theorem1 | `binomialTail_tilt_lower`, `binomialTail_shifted_tilt_lower`, `binomialTail_rough_lower` | Biased product normalization, moments, Chebyshev and likelihood ratio prove the shifted tilt and uniform rough lower estimate. |
| B1 — §2 measurement | `theorem2_parallel_upper` | The displayed complementary effects are PSD, sum to the identity, and are realized by a physical parallel circuit. |
| B2 — §2 optimal measurement | `canonical_real_measurement`, `canonical_parallel_measurement_realized`, `canonical_fixed_weight_optimum`, `parallel_spectral_error_bounds` | Both physical/canonical directions; attained sign measurement for fixed weights; (1−√r)/2≤average error≤(1−r)/2 after optimizing weights. |
| B3 — §2 optimal measurement | `weighted_absolute_trace_bounds` | Both trace-absolute inequalities for genuine Hermitian involutions and normalized nonnegative weights. |
| B4 — §2 lower bound | `fourierSquareKernel_diagonalization`, `fourier_square_global_gap`, `weight_closeness_from_spectral_gap`, `canonicalAverageError_lower` | Actual Walsh diagonalization and autocorrelation gap, followed by weight closeness and the canonical-to-physical lower bound. |
| B5 — §2 lower bound | `block_involution_absolute_trace_defect` | Tr(I−|J|)=|C|−Tr|H| for actual block involutions, including singular matrices and unequal block sizes. |
| B6 — §2 lower bound | `block_absolute_diagonal_defect_bound`, `nonnegative_diagonal_perturbation`, `diagonal_mass_square_le` | Actual PSD absolute-value defect, diagonal bound, and fourth-mass perturbation estimates used in the Fourier lower bound. |
| C3 — §2 random signs | `cubeAutocorrelation_max_tail`, `cubeAutocorrelation_high_probability`, `correlationThreshold_tendsto` | Uniform truth-table law; every nonzero XOR shift paired explicitly; simultaneous autocorrelation tail and high-probability limit. |
| C4 — §2 auxiliary random signs | `quantumKappa_variance` | Eκ=3−2/N and Varκ=24N(N−1)(N−2)/N⁴, including n=0; budget-independent concentration. |
| B7 — §2 explicit separation | `symmetricBentFunction_autocorrelation`, `symmetricBentFunction_flat`, `symmetricBentFunction_kappa` | The literal symmetric quadratic function for even n, its flat Walsh spectrum and κ=1, with the physical parallel obstruction. |
| A7 — §2 explicit separation | `Hamming.hamming_count_fixed_error_cubeRoot`, `Hamming.symmetricBent_fixed_error_cubeRoot`, `symmetricBent_quantumError_tendsto_zero` | Actual all-input finite Hamming-weight readouts at n/2+O_ε(n^(1/3)) queries, unconditional physical upper for the symmetric bent function, and its rounded-budget vanishing-error consequence. The proof discharges the transport and counting hypotheses. |
| B8 — §2 proposition | `parallelError_simplex_upper`, `quantumError_simplex_upper` | Actual simplex states, orthogonal class geometry, complete PSD effect, exact Born probabilities, and physical realization. |
| A8 — §2 proposition | `quantumError_one_missing_singleton_exact`, `quantumError_one_missing_cosingleton_exact`, `readout_nonNeedle`, `worstQuantumError_one_missing_exact` | For every n>0, E(n,n−1)=1/(1+(2ⁿ−1)²); singleton bounds and a constructive binary-oracle exact-query classification. |
| B9 — §2 proposition | `parallelError_bent_exact_one_missing`, `parallelError_symmetricBent_exact_one_missing` | Exact physical parallel error 1/(2(N+1)) for every positive-n bent function, with a matching simplex algorithm. |
| D1 — §3 cone | `isSOS_range_iff_supported_gram`, `isSOS_range_isClosed`, `dual_sos_range_iff_posSemidef`, `fourier_complexSOS_iff` | Supported PSD Gram representation, closedness of the actual SOS cone, its exact matrix dual, and real/complex correspondence. |
| D2 — §3 proof | `worstSOSError_dual_formula`, `fourier_complexSOS_iff` | The maximum over functions of individual error infima equals the attained normalized-dual negative-mass maximum. |
| D3 — §3 proof | `BackgroundGSW.gswPMF_quadForm_le_norm_sq` | Actual well-founded Gram–Schmidt Walk construction and covariance bound, with standard axiom dependencies. |
| D4 — §3 proof | `projection_signing_distribution`, `negativeMass_projection_upper`, `quantum_sos_upper` | Constructed finite sign law, coordinate residual second moments ≤γ², and the SOS upper bound including γ=0. |
| D5 — §3 last paragraph | `quantum_sos_one_missing` | For every n>0, the worst SOS error at n−1 equals 1/(1+(2ⁿ−1)²). |
| C5 — §4 | `binomialTail_large_deviation`, `binomialTail_moderate_deviation`, `binomial_central_limit`, `binomial_parity_parameter_limit` | Moderate/large-deviation log-tail estimates and the central limit theorem for the actual finite fair-binomial law. |
| E1 — §4 table | `sosThreshold_moderate_limit`, `parallelThreshold_moderate_limit`, `parallelThreshold_linear_limit`, `sosThreshold_linear_limit`, `quantumThreshold_linear_subseq_bounds`, `quantumThreshold_moderate_subseq_bounds` | Every displayed table entry, including inverse-rate existence, unrestricted subsequential intervals and critical/supercritical saturation. |
| M1 — Introduction: model hierarchy | `parallelFeasibleErrors_subset_quantum`, `quantumError_le_parallelError`, `quantumFeasibleErrors_subset_sos`, `sosError_le_quantumError`, `worstSOSError_le_worstQuantumError`, `worstQuantumError_le_worstParallelError` | Per-function and worst-function SOS≤unrestricted≤parallel inequalities, preserving both outcome probabilities in the physical bridges. |

## Model and optimization correspondence

`PhysicalBitCircuit` has a normalized initial vector, standard bit-oracle
calls and input-independent unitary interleavings. It admits arbitrary finite
ancillary registers and complete final binary instruments. `BitCircuit`
allows fixed linear maps only as a degree overapproximation; it does not
define the physical optimum.

`quantumError`, `parallelError` and `parallelAverageError` take the appropriate
input-error infimum over these actual algorithms. Both canonical/physical
parallel directions preserve both outcome probabilities, including zero
canonical weights. Infima need not have an optimizing quantum algorithm:
the proofs use algorithms arbitrarily close to an infimum where sufficient,
and construct an attaining algorithm where exact attainment is asserted.
The finite maximum over truth tables is represented by the appropriate
supremum; its order relative to the per-function infima is preserved.

The SOS model admits an arbitrary finite number of complex low-degree
squared moduli. Its real PSD Gram representation is proved equivalent to
this cone. Closedness, normalized-dual compactness and attainment are proved
before the exact dual formula is used.

The exact-query classification used at n−1 queries constructs fixed
unitaries and computational-basis readout algorithms in the modulus-two
bit-oracle model. These are then embedded in the physical model with the
same query count; exact computation is not inferred solely from an error
infimum being zero. The three-bit residual cases use explicit rational PSD
Gram certificates and a proved operational Gram-to-unitary converse.

## Adaptive Hamming-weight construction

A7 is proved. The endpoint
`Hamming.hamming_count_fixed_error_cubeRoot` constructs actual finite
modulus-two readout algorithms, with a query cap on every outcome and
wrong-count Born mass bounded on every input. Its proof includes coarse
estimation, a known skip/walk branch, coherent matching preparation,
the one-query real walk, global analytic transport, and capped cleanup.
The amplification depth and all asymptotic constants are chosen before
the dimension and every coarse output label.

`Hamming.symmetricBent_fixed_error_cubeRoot` proves
`FixedErrorCubeRootUpperBound symmetricBentFunction` with no algorithm,
transport or quantum-error bound as a hypothesis. `symmetricBent_quantumError_tendsto_zero` applies the rounding and
fixed-error-to-vanishing-error lemmas and proves the adaptive half of the
explicit separation unconditionally.

The implemented walk is the checked one-query WZ variant. It does not
assert that the source's literal partial compression is globally unitary.
The true-input radial embedding is an analysis map, never a free gate.
See `quantum-audit/hamming-final-assembly.md` for the operational,
quantifier and resource audit, and `hamming-source-review.md` for the
relation to the cited proof. This inventory concerns mathematical
statements, not a literal transcription of every prose argument or a
certification of bibliographic priority.
