# Quantum §2: deterministic matrix audit

## Checked finite statements (first batch)

All statements below use actual finite real matrices/functions, not a
postulated trace bound. Their dependencies are only `propext`,
`Classical.choice`, and `Quot.sound`.

| Source step | Lean module and theorem | Exact scope |
| --- | --- | --- |
| Weighted Cauchy–Schwarz factor ≤1 | `QuantumMatrixWeights.orthogonal_weighted_square_sum` | From `W Wᵀ=Wᵀ W=I` and `∑u²=1`, proves `∑ᵢⱼuᵢuⱼWᵢⱼ²≤1`; no nonnegativity of u is needed for this step |
| Trace test squared ≤uᵀKu | `QuantumMatrixWeights.weighted_trace_square_le` | For nonnegative unit weights and any real U, bounds `(∑uᵢuⱼUᵢⱼWᵢⱼ)²` by `∑uᵢuⱼUᵢⱼ²`; W must be orthogonal |
| Contraction trace test | `QuantumMatrixWeights.contraction_weighted_square_sum`, `contraction_weighted_trace_square_le` | The same bound for any real W with every row and column square sum ≤1; this supports direct testing of POVMs without constructing a spectral sign |
| Two Gram defects | `QuantumMatrixBlocks.block_involution_defects` | From the actual block matrix `[[J,X],[Xᵀ,H]]²=I`, obtains `I−J²=XXᵀ` and `I−H²=XᵀX` |
| Trace/diagonal Gram mass | `QuantumMatrixBlocks.block_involution_trace_defect`, `block_involution_diagonal_defect` | Exact entry/trace identities with sums of squared entries of X |
| Rectangular trace identity | `QuantumMatrixBlocks.rectangular_gram_trace` | `Tr(XXᵀ)=Tr(XᵀX)`; this alone is not the nonlinear square-root trace identity |
| Nonnegative diagonal perturbation | `QuantumMatrixPerturbation.nonnegative_diagonal_perturbation` | For `b≥0,c≥0`, proves `∑bᵢuᵢ²≥c²∑bᵢ−2c√(∑bᵢ²)√(∑(uᵢ−c)²)` |
| Diagonal fourth-mass estimate | `QuantumMatrixPerturbation.diagonal_mass_square_le` | If `0≤bᵢ≤∑ⱼ∈C Kᵢⱼ` and every column square sum ≤σ, then `∑bᵢ²≤|C|²σ` |
| Actual two-effect POVM | `QuantumMatrixMeasurement.interrogationEffect_posSemidef`, `interrogationEffect_sum` | The explicit sandwich effects `(1/2)(I±A)(I+A²)⁻¹(I±A)ᵀ` are PSD and sum to I for every real Hermitian A |
| Inverse/effect operator bounds | `QuantumMatrixMeasurement.interrogation_inverse_le_identity`, `interrogationEffect_le_residual_gram` | Actual PSD inequalities `I−(I+A²)⁻¹≥0` and `G_s≤(1/2)(I+sA)(I+sA)ᵀ` |
| State quadratic bound | `QuantumMatrixMeasurement.interrogationEffect_quadratic_le` | Testing the PSD difference gives error quadratic form ≤one half of the squared real residual norm |
| Projection Pythagoras/contraction | `QuantumMatrixProjection.projection_pythagoras`, `projection_square_sum_le`, `projected_orthogonal_square_sum_le` | For actual symmetric idempotent P and orthogonal F, squared Euclidean norm contracts under PF |
| Column mass | `QuantumMatrixProjection.projection_column_square_sum`, `complementary_projection_column_square_sum` | The column square sums of P and I−P equal Pₓₓ and 1−Pₓₓ, respectively |
| State residual identity | `QuantumMatrixProjection.projected_sign_residual` | For `P²=P`, `s²=1`, `Fe=s e`, proves `(I−sPFP)Pe=sPF(I−P)e` |
| Universal explicit measurement error | `QuantumParallelInterrogation.interrogation_column_error_le`, `normalized_interrogation_error_le` | The actual binary POVM on normalized column `Peₓ/√Pₓₓ` has error ≤`(1−Pₓₓ)/(2Pₓₓ)` for a symmetric projection P and symmetric orthogonal F with `Feₓ=s eₓ` |

The namespace of all these declarations is `AiMath.Quantum`; the module prefix
in the table identifies the file rather than an additional namespace.

## Outstanding integration dependencies

1. Construct the orthogonal spectral sign of the compressed self-adjoint
   matrix and identify its trace test with the trace norm. The weighted
   inequality above does not by itself prove the optimal-measurement formula.
2. The displayed optimal-error/trace-norm formula still needs binary quantum
   measurement optimization (Helstrom) for the actual query-state model.
   For the headline lower bound this can instead be bypassed: test every
   POVM directly using contraction weighted traces and the now-proved
   diagonal-|J| bias domination in `QuantumMatrixSpectralBias`.
3. Complete the physical parallel-algorithm representation and transport
   arbitrary complex measurements to the canonical real-state model.
4. Integrate the proved actual Fourier matrix bound with random-sign
   probability estimates and the uniform/worst-input asymptotic statements.

No complete Theorem 2 claim follows from the currently checked batch.

For the universal upper bound, the finite linear algebra through the literal
γ/(2α) coefficient is now checked. The remaining bridge is realizing the
normalized Walsh projection column by at most q parallel bit-oracle queries,
and identifying α with the actual cutoff's binomial mass. The real-matrix
construction is sufficient for an explicit upper bound; arbitrary complex
algorithms must still be handled for lower bounds.

The fourth-mass and perturbation estimates retain arbitrary σ; with the
manuscript's σ=κ/N the relative perturbation is O(√(γκ)). Thus this finite
part does not require bounded κ: γκ→0 is sufficient once the remaining
spectral/model bridges are proved.

## Nonlinear spectral batch

The following statements have been kernel-checked with only the three
standard logical axioms.

- `QuantumMatrixSpectralTrace.rectangular_positive_power_trace`: all positive
  power traces of AB and BA agree, with arbitrary rectangular sizes.
- `QuantumMatrixSpectralTrace.rectangular_polynomial_trace`: the same for
  every polynomial p with p(0)=0, retaining the necessary zero-constant condition.
- `QuantumMatrixSpectralCalculus.rectangular_cfc_trace` and
  `rectangular_gram_cfc_trace`: every real function f with f(0)=0 has equal
  CFC traces on XXᵀ and XᵀX. The proof interpolates f on the actual finite
  spectra together with zero, then applies the polynomial trace identity.
- `QuantumMatrixSpectralDefect.hermitian_compression_defect_cfc`: applying
  f(t)=1−√(1−t) to I−J² gives precisely I−CFC.abs J, by CFC composition.
- `QuantumMatrixSpectralDefect.block_involution_absolute_trace_defect`:
  **the literal nonlinear identity** `Tr(I−|J|)=card(C)−Tr|H|` for the
  Hermitian blocks of an actual symmetric block involution. Singular blocks
  and unequal sizes are included.
- `QuantumMatrixSpectralBounds.hermitian_absolute_trace_square_le` and
  `hermitian_absolute_trace_le`: `Tr|H|²≤m Tr(H²)` and consequently
  `Tr|H|≤m√δ` whenever `Tr(H²)≤mδ` and δ≥0.
- `QuantumMatrixSpectralOrder.hermitian_absolute_defect_order` proves the
  actual PSD inequalities `I−|J|≥0` and `|J|−J²≥0` from `I−J²≥0`.
  `block_absolute_diagonal_defect_bound` then proves exactly
  `0≤b_i≤Σ_j X_ij²` for the nonlinear defect of the block involution.
- `QuantumMatrixSpectralBias.psd_product_trace_nonneg` uses a CFC square-root
  sandwich to prove positivity of Tr(AB) for two PSD matrices, even when
  AB is not Hermitian.
- `QuantumMatrixSpectralBias.measurement_bias_absolute_trace_le` proves for
  **every** actual binary real POVM G (G and I−G PSD)
  `Tr((2G−I)TJTᵀ)≤Tr(T|J|Tᵀ)`. It requires no assumed optimal measurement
  and no Helstrom theorem.
- `QuantumMatrixSpectralEffect.psd_effect_square_defect` proves G²≤G for
  every actual binary POVM. `effect_bias_row_column_square_le` derives the
  row and column contraction bounds for W=2G−I, and
  `effect_weighted_trace_square_le` proves the literal squared-bias bound
  by `∑ᵢⱼuᵢuⱼUᵢⱼ²` for every such POVM and every nonnegative unit weight vector.
- `QuantumMatrixSpectralEffect.binary_povm_weighted_bias_square_le` is the
  same result for the literal bias trace `Tr((2G−I)DUD)`, not merely an
  unspecified scalar. `weighted_bias_trace_expansion` proves the indexing.
- `QuantumMatrixSpectralBias.measurement_error_diagonal_defect_le` proves
  the literal `Σu_i²b_i≤1−bias` step for every actual POVM.
- `QuantumMatrixSpectralGap.weight_closeness_from_spectral_gap` proves
  `Σ(u_i−c)²≤16γ` in the low-error branch e≤γ, from the explicit Rayleigh
  bound with parameter ρ≤1/2. The actual matrix K is an argument; the
  Fourier block must prove its gap rather than assuming it certified.

## Composed deterministic lower theorem

`QuantumMatrixSpectralLower.deterministic_parallel_error_lower` has been
kernel-checked and composes the actual POVM, CFC, trace and perturbation
arguments. For m=card(C), c the constant unit vector on B, it yields

```
1−Tr((2G−I)DJD)
  ≥ c² m (1−√(γ+ρ)) − 8 c m √σ √γ.
```

The explicit remaining inputs are the Rayleigh spectral gap for K_ij=J_ij²,
the actual missing-block bound Tr(H²)≤m(γ+ρ), and the actual cross-column
fourth-mass bound Σ_i X_ij⁴≤σ. The high-error branch uses c²m≤2γ.

`QuantumMatrixSpectralNormalized.deterministic_parallel_error_lower_normalized`
then proves the literal finite bound

```
(1−bias)/2 ≥ (γ/2) (1−√(γ+ρ)−16√(γκ)).
```

Its dimension/mass hypotheses are γ≤c²m≤2γ and mσ=γκ. For the manuscript
parameters these follow from c²=1/|B|, γ=|C|/N≤1/2, σ=κ/N. The theorem
allows arbitrary κ≥0 and needs only γκ→0 for the asymptotic conclusion.
It does not assume existence of an optimal measurement or use Helstrom.

## Actual Fourier specialization

The following source inputs are now derived for actual truth-table/Fourier
matrices, rather than retained as assumptions:

- `QuantumParallelFourierMatrices.cutoff_fourier_blocks_involution` proves
  that the actual retained/missing submatrices of the sign Fourier matrix
  form the required symmetric involution.
- `signFourierMatrix_column_fourth_mass` proves exact full-column fourth
  mass by the symmetric-difference permutation. The cross-block bound is
  `crossFourierMatrix_column_fourth_mass_scaled` in literal κ/N form.
- `QuantumParallelFourierDimensions` proves card(B)+card(C)=N,
  nonempty B, the constant-unit weight normalization, γ=card(C)/N,
  γ≤|C|/|B|≤2γ for γ≤1/2, and the fourth-mass scaling identity.
- `QuantumParallelFourierGap.retainedFourierMatrix_gap` derives the actual
  normalized Rayleigh bound by zero extension and the parent's proved
  autocorrelation diagonalization/global gap.
- `QuantumParallelFourierFrobenius.missingFourierMatrix_frobenius_from_autocorrelation`
  applies the same global gap to the literal missing-set indicator and
  proves the required Tr(H²)≤|C|(γ+ρ).
- `QuantumParallelFourierLower.actual_parallel_fourier_error_lower` now
  discharges **all** the finite-matrix/Fourier premises of the normalized
  lower theorem. Its remaining premises are: the actual truth table has
  signs; each nonzero-shift autocorrelation ≤ρ with 0≤ρ≤1/2; γ≤1/2;
  G,I−G are PSD; and u is a nonnegative unit vector on the retained indices.

## Canonical uniform-input error bridge

`QuantumParallelFourierBias` is compiled and frozen. Its canonical state is
the actual real vector `S ↦ u(S) χ_S(x)`. `canonicalParallelState_norm_square`
proves its normalization, and `canonicalParallelAcceptance_bounds` proves
the Born quadratic form lies in [0,1] for a genuine binary POVM.

`canonical_average_bias` proves the literal uniform-input Walsh average
equals `Tr((2G−I)DJD)`. `canonicalAverageError_eq_bias` identifies the
defined average error with `(1−bias)/2`. The separate theorem
`canonicalAverageError_boolean` identifies the signed expression with the
usual Boolean per-input error (`p` or `1−p` according to the truth table).
Thus the error is not merely an unnamed scalar or a postulated trace norm.

`canonicalAverageError_lower` is the final finite quantitative lower bound
for **every** canonical real-state binary POVM, with all matrix and Fourier
steps discharged. Its source conditions are exactly those listed above.
The parent integrates it with the probability block and the physical
parallel-algorithm representation. Importing
`AiMath.QuantumParallelFourierBias` imports the complete new lower-bound
dependency closure, including all ten spectral modules.

No complete Theorem 2 status is inferred solely from this conditional
deterministic theorem: its remaining Fourier/probability/model inputs
must be closed and audited separately.
