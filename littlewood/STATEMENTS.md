# Proof map for the Littlewood development

The numbering follows the [bundled manuscript](paper/main.tex). These names refer to the implementation. The five public comparison targets are listed in the [project README](README.md).

## Main theorem entry points

All names below are in namespace `AiMath.Littlewood`.

| Manuscript assertion | Proved theorem |
| --- | --- |
| Theorem 1.1, rational irreducible noncyclotomic remainder and full cyclotomic tail | `manuscript_theorem_11` |
| Corollary 1.2, full-sequence expansion, improved odd-coefficient error, least-prime equivalent | `corollary_12_quantitative` |
| Theorem 1.3, unrestricted monic integral competitors | `theorem_13` |
| Probability of rational irreducibility tends to one | `signProbability_rational_irreducible_tendsto_one` |
| Integer-sequence autocorrelation uniqueness | `integer_sequence_uniqueness_exponential_probability` |
| Closed conjunction of all these results | `littlewood_manuscript_results` |

The conjunction is proved without mathematical input hypotheses. Its target
definitions and proof are in [LittlewoodManuscriptResults.lean](AiMath/LittlewoodManuscriptResults.lean).
Theorem 1.3's exact counting target, on n independent fair signs and arbitrary
integer competitor coefficients, is in [LittlewoodTargets.lean](AiMath/LittlewoodTargets.lean).
The corollary's coefficient-count convention N=n+1 and arithmetic filters
are in [LittlewoodCorollary12Targets.lean](AiMath/LittlewoodCorollary12Targets.lean).
The least-prime arithmetic filters are separately proved nonvacuous.

## Intermediate estimates

The following proof groups cover the intermediate arguments.
It covers the fixed-divisor estimate; finite lift model; norm budgets;
gcd image, dimension, uniformity and coordinate projections; exposure tests
and predictable activity; sparse alternative; the reciprocal-factor bound;
cyclotomic counts and tails; exact small-factor probabilities and arithmetic;
and the local collision asymptotic.

The final audit additionally closed these sharper expressions independently:

| Expression in the text | Formal evidence |
| --- | --- |
| Uniform integral divisor count with its displayed rate | `uniform_quantitative_monic_divisor_count` |
| Actual sparse-polynomial binomial count and density rate | `nonzero_sparse_count_small_density` |
| Exact H(eta)+eta log 8 prescription rate | `singlePrescription_entropy_26` |
| Separation prime in (log(n)^4, 2 log(n)^4] and arbitrary sparse ternary polynomials | `exists_exact_ternary_separation_prime` |
| Spacing-two Gaussian sum, both parities, exponential error | `collision_gaussian_sum_exponential_error` |
| Integer-indexed discarded binomial collision sum | `integer_binomial_collision_cutoff_tail` |
| Uniform pointwise binomial approximation in the central window | `uniform_binomial_central_approximation` |

The last theorem uses the actual atom b_m(t)=Pr(S_m=t). It proves, with one
threshold chosen before t, that for the correct parity and |t|<=m^(9/16),

```
abs(b_m(t)/(sqrt(2/(pi*m))*exp(-t^2/(2*m)))-1)
  <= (8/m)*(1+abs(t)^4/m^2).
```


## Detailed statement correspondence

| Manuscript location | Formal evidence | Audit status |
| --- | --- | --- |
| Introduction irreducibility limit | `signProbability_rational_irreducible_tendsto_one` | Proved on the native monic law |
| Theorem 1.1, both inequalities | `manuscript_theorem_11` | Proved over Q, common c,C, full cyclotomic multiplicities |
| Corollary 1.2, all three quantitative assertions | `corollary_12_quantitative` | Proved, including nontrivial arithmetic subsequences |
| Theorem 1.3 | `theorem_13` and `Theorem13` | Exact n-bit counting target proved |
| Abstract and §1 autocorrelation consequence | `integer_sequence_uniqueness_exponential_probability` | Proved for n+1 fair signs and unrestricted integer arrays |
| (2.1), fixed divisor | `signProbability_fixed_divisor_bound` | Proved |
| §2.1 binary divisor count | `LittlewoodBinaryDivisorAsymptotics` | Uniform exp(O(n/log n)) bound proved |
| §2.1 integer divisor count | `uniform_quantitative_monic_divisor_count` | Exact stronger displayed rate proved |
| Cyclotomic product count | `LittlewoodCyclotomicSubexponential` | Products with multiplicities included |
| Lemma 2.1 | `sparse_lemma_21`, `nonzero_sparse_count_small_density` | Full probability statement and precise binomial count with its varying-density rate proved |
| (2.2)–(2.4), reversal and norm budgets | `LittlewoodIntegerCompanion`, `LittlewoodReciprocal`, `LittlewoodNorm` | Proved |
| §2.3 gcd image and projections | `LittlewoodGcdImageEndpoints` and dependencies | Exact image, kernel dimension, uniformity and both projections proved |
| (2.5), two-block tail | `two_block_quarter_tail` and lift transport | Proved with a stronger prefactor of one |
| (2.6), prescriptions | `singlePrescription_entropy_26`, `singlePrescription_card` | Exact H(eta)+eta log 8 rate proved, with explicit vanishing correction; actual exceptional sets and residue assignments counted |
| (2.7), (2.8), exposure and active indices | `LittlewoodCoefficients`, exposure modules and prescription unions | Complete necessary tests and probability bounds proved |
| Small-factor sparse alternative | `LittlewoodSparseWindowAlternative` | Ambient reversal and original sign model retained |
| Lemma 3.1 | `lemma_31` | Full probability statement proved |
| Literal separation assertion in §3 | `exists_exact_ternary_separation_prime` | Exact interval and arbitrary ternary polynomials proved |
| (4.1) | `signProbability_cyclotomic_degree_tail_half_isBigO` | Full half-integer power proved |
| Fixed finite cyclotomic intersections | `LittlewoodPeriodicDivisorAsymptotics` | Full summed-degree exponent proved |
| Necessary-condition table | `sign_small_cyclotomic_necessary_conditions` | All five factors proved samplewise |
| (4.2), exact linear mass and error | `LittlewoodLinearFactors`, `LittlewoodLinearAsymptotics` | Proved via explicit central-binomial bounds |
| Exact joint mass and Φ₄ cancellation | `signProbability_linear_pair_mass`, `signProbability_cyclotomic_four_mass_four_mul` | Proved |
| (4.3), binomial collision formula and relative error | `LittlewoodPrimeDivisorFormula`, `LittlewoodCollisionRelativeError` | Proved by an alternative Fourier/lattice argument |
| Gaussian-sum exponential error after (4.3) | `collision_gaussian_sum_exponential_error` | Literal spacing-two sum, both parities, half-integral main term and exponential error proved |
| Binomial cutoff tail after (4.3) | `integer_binomial_collision_cutoff_tail` | Literal integer-indexed sum of powered masses bounded by 2 exp(-m^(1/8)/2) |
| Uniform pointwise binomial approximation after (4.3) | `uniform_binomial_central_approximation` | Actual atom, parity, central window, uniform threshold and explicit relative constant 8 proved |
| Final least-prime classification | `LittlewoodLeastPrimeOrders` and equivalent | Proved |
