# Quantum probability block: checked scope

All modules listed below have compiled with `autoImplicit=false`. Printed
axiom dependencies of the endpoint theorems are limited to `propext`,
`Classical.choice`, and `Quot.sound`. No manuscript source was edited.

## Sample spaces and definitions

`Cube n = Fin n → Bool`. A random Boolean function is a uniform element of
`Cube n → Bool`, with real sign `fairSign b = if b then -1 else 1`. Probabilities
and expectations are actual finite normalized sums, using the pinned vendor
`uniformProbability` and `uniformAverage` definitions. They do not postulate
independence or concentration. Enumeration-implementation differences are
transported by proved equality of `Fintype` instances.

`binomialTail n q` is the event that the number of true bits in a uniform
n-bit word exceeds q. `binomialTail_eq_sum` proves that this is exactly
`Σ_{k>q} choose(n,k)/2^n`.

## Manuscript correspondence

| Source claim | Formal evidence | Status |
| --- | --- | --- |
| §1 fair-binomial upper bound | `QuantumTailBinomial.binomialTail_hoeffding`: for n>0, q≥n/2, tail ≤ exp(−2(q−n/2)²/n) | Proved |
| §1 Chernoff relative-entropy upper bound | `QuantumTailChernoff.binomialTail_chernoff`: for n>0, n/2≤q<n, tail ≤ exp(−nI(q/n)) | Proved |
| §1 tilted interval probability ≥3/4 | `QuantumProbabilityBiased` proves actual product normalization, mean np and variance np(1−p); `QuantumProbabilityChebyshev.biased_count_central_mass` derives the interval bound | Proved |
| §1 likelihood-ratio lower bound | `QuantumTailLikelihood.binomialTail_tilt_lower`, then `QuantumTailShift.binomialTail_shifted_tilt_lower` at p=(q+1)/n+1/√n | Proved with the source's p<1 and q≥n/2 conditions |
| §1 −log γ ≤ C(1+(q−n/2)²/n) | `QuantumTailLog.binomialTail_neg_log_le`: explicit C=65, n≥256 and n/2≤q≤5n/8; parameter p≤3/4 is derived from these hypotheses | Proved |
| §2 nonzero-shift autocorrelation concentration | `QuantumProbabilityCube.cubeAutocorrelation_abs_tail`: probability ≤2 exp(−Nt²/4); `cubeAutocorrelation_max_tail` unions over N−1 shifts | Proved on the original full truth-table space |
| §2 ρ tends to zero with high probability | `QuantumProbabilityHighProbability.cubeAutocorrelation_high_probability`: threshold √(8 log N/N), failure ≤2/N; `correlationThreshold_tendsto` | Proved |
| §2 expected κ=3−2/N | `QuantumProbabilityWalsh.quantumKappa_expectation`, with the model's actual Walsh Fourier normalization | Proved |
| §2 explicit Var κ formula | Not needed by the alternate formal probability argument below | Not yet proved |
| §4 log γ=−(2b²+o(1))L for q=⌊n/2+b√(nL)⌋ | `QuantumTailBudgets.binomialTail_moderate_budget`, b>0, L→∞ and L/n→0 | Proved, including floor errors |
| §4 log γ=−nI(s)+o(n) for q=⌊sn⌋ | `QuantumTailBudgets.binomialTail_linear_budget`, 1/2<s<1 | Proved, including floor errors |
| §1 central-limit statement used by the parity restriction | `QuantumProbabilityCentralLimit.binomial_central_limit` and `binomial_parity_parameter_limit` at exact rounded budget q=⌊n/2+c√n⌋, c≥0 | Proved |

## Alternate fourth-moment argument

`QuantumProbabilityMoments` proves the exact fair-sign fourth moment
`3m²−2m` by splitting one independent bit, then proves invariance under every
fixed sign mask using an explicit XOR permutation. `QuantumProbabilityWalsh`
identifies those masks with the actual Walsh characters, so κ is literally
`N Σ_S Fourier(F,S)^4`, not an abstract parameter with assumed moments.

`quantumKappa_small_tail` proves `Pr(κ≥1/√γ)≤3√γ`. The combined endpoint
`quantum_good_parameters_probability` bounds the probability of either
`ρ≥√(8 log N/N)` or `κ≥1/√γ` by `2/N+3√γ`.
`quantum_good_parameters_failure_tendsto` proves that this tends to zero for
every positive sequence γ→0.

On the complement, γκ<√γ. Thus the deterministic perturbation term involving
√(γκ) vanishes. This proves the probability input needed for the leading
constant without the manuscript's stronger κ variance calculation. It does
not certify that explicit variance formula, nor the matrix/measurement steps.

## Exact binomial asymptotics

`QuantumTailLikelihood` derives the per-word likelihood identity from the
explicit Bernoulli product density. `QuantumTailChernoff` derives the upper
bound by the same identity and normalization, rather than assuming an MGF
bound. `QuantumTailLargeDeviation` proves the rate for every integer budget
sequence q(n)/n→s∈(1/2,1).

For moderate deviations, `QuantumTailTaylor.binomialRate_centered_error`
proves `|I(1/2+d)−2d²|≤40d⁴`. The scaled-limit theorem derives the coefficient
2 from this remainder. `QuantumTailModerateScaling` proves both ordinary and
tilted parameter scalings. `QuantumTailModerateConditions` proves eventual
admissibility and that the square-root log-odds correction is o(L).
`QuantumTailModerateDeviation` then squeezes the actual log tail between
these proved estimates. `QuantumTailBudgets` proves the natural-floor
rounding needed for the exact query budgets stated in §4.

The only reused authored analytic file is
`AiMath.LittlewoodBinomialEntropyTaylor`. Its imports are solely
`Mathlib.Analysis.SpecialFunctions.Log.Deriv` and `Mathlib.Tactic`; it contains
pure logarithm remainder estimates and does not import the Littlewood proof
graph. The original file is unchanged.

## Central limit theorem and Gaussian normalization

`QuantumProbabilityUniformMeasure` proves that the actual finite uniform word
measure is a product of fair-bit measures and that every event's real measure
equals the existing finite `uniformProbability`. One-bit mean zero and second
moment one are proved by exact two-point integration.

`QuantumProbabilityCharacteristic` derives the finite-sum characteristic
function from that product law, then applies Mathlib's proved centered,
variance-one characteristic-function limit and Lévy convergence theorem.
There is no assumed iid representation or central-limit statement.

`QuantumProbabilityNormalCDF` identifies the standardized count literally
with `(2Z−n)/√n`, proves fixed-cutoff CDF convergence by Portmanteau, and proves
the Gaussian CDF's continuity using atomless finite-measure integration.
`QuantumProbabilityMovingCDF` proves convergence at any convergent moving
cutoff by monotonicity and continuity. `QuantumProbabilityCentralLimit`
proves the exact rounded central-budget threshold tends to 2c and derives
`α→Φ(2c)` and `θ→2Φ(2c)−1` on the original finite word sample spaces.

`QuantumProbabilityNormalProperties` proves Φ(0)=1/2 by Gaussian reflection
invariance and absence of an atom at zero, plus monotonicity and the limit
`2Φ(2c)−1→0` as c→0. All normalization and continuity inputs used by the parity
restriction are therefore accounted for.

## Exact fourth-moment variance and concentration

`QuantumProbabilityEighthMoments` proves the sixth and eighth fair-sign
moments by one-bit recurrences. `QuantumProbabilityMaskSplit` constructs an
actual bijection splitting the coordinates of a balanced Walsh mask into two
independent blocks. `QuantumProbabilityMixedMoments` and
`QuantumProbabilityCoefficientMoments` derive the mixed fourth moments from
these block laws. `QuantumProbabilityKappaVariance.quantumKappa_variance`
then proves, for every n including n=0, the manuscript's exact formula
`Var κ = 24 N(N−1)(N−2)/N⁴`, where N=2ⁿ. This is a different checked proof of
the displayed identity, using sixth/eighth moments rather than counting 24
permutations. `QuantumProbabilityKappaConcentration` proves `Pr(κ≥4)≤24/N`
and the budget-independent combined bad-event bound `26/N`.

## Query threshold integration

`QuantumTailThresholds` and `QuantumTailLargeThresholds` turn finite
pointwise error envelopes into integer-budget brackets using the proved
moderate/large binomial rates. `QuantumTailThresholdNormalization` proves
the rounding and squeeze steps converting such brackets into an actual
normalized threshold limit. Their inputs are finite error bounds, never the
asymptotic conclusion being established.

`QuantumTailUnrestricted` proves monotonicity of the literal physical-query
feasible sets, errors and worst-function errors. Combining the already
proved physical bounds `γ²/32≤E≤γ` gives actual moderate-deviation brackets
below coefficient 1/2 and above coefficient 1/√2, and large-deviation
brackets with rates `2I(s)` and `I(s)`. These are bounds, not an asserted
exact unrestricted threshold constant.

`QuantumTailSOS` proves actual low-degree cone inclusion using the checked
complex/real SOS correspondence and Fourier-space inclusion. It proves
monotonicity of the actual optimum and global envelopes `γ²/32≤E_sos≤2γ²`.
`sosThreshold_moderate_limit` consequently proves the normalized threshold
limit 1/2 for every L→∞ with L/n→0. No monotonicity or desired error-envelope
conclusion is left as a premise at this endpoint.

`QuantumTailParallelRates` derives γ→0 at the actual rounded moderate
budgets and combines this with the proved physical Main2 asymptotic to
obtain eventual bounds `γ/4≤E_parallel≤γ`. Translation to the least parallel
query budget uses physical budget monotonicity, proved in the query-model
block; it is not inferred merely from a Fourier cutoff analogy.
`QuantumTailParallel.parallelThreshold_moderate_limit` proves the actual
normalized moderate threshold limit 1/√2.

`QuantumTailUniformGates` proves direct finite physical-query threshold gates
from the logarithmic lower-tail estimate and Hoeffding upper bound.
`QuantumTailUniformLarge` proves uniform bounds with explicit constants
1/64 and 2, valid in the lower bound for n≥256,L≥512 and in the upper bound
for n≥1,L≥1, including saturation when L≫n.
`QuantumTailUniformAssembly` proves error monotonicity and reduces the fully
uniform Main1 statement for all L≥1, e^(-L)≤ε₀ to the actual eventual
fixed-ε₀ threshold lower bound n/2+c√n.
`QuantumTailParityScalar` chooses a positive central-budget slope using the
actual Gaussian CDF continuity and the limiting parity error 1/10.
`QuantumTailParityThresholdCore` checks the CLT/rounding composition against
the finite parity gate. `QuantumTailParityThreshold` supplies that gate from
the proved actual MSS frame partition and physical-query compression.
Its `quantumThreshold_uniform` proves Main1 for every fixed
0<ε₀<1/10, uniformly over all 0<ε≤ε₀, with no remaining finite-gate, CLT,
concentration or threshold assumption. The upper absolute constant is 2;
the lower positive constant is constructed from the chosen parity slope.

## Linear thresholds and saturation

`QuantumTailInverseRate` proves global continuity of the actual binomial
rate using continuity of x log x, proves strict monotonicity on [1/2,1]
from its derivative log(s/(1−s)), and constructs its inverse by the
intermediate value theorem. It proves the exact inverse comparisons and
r(a)=1 for a≥log 2, including equality at the transition.

`QuantumTailLinearNormalization` combines the checked integer-budget rate
tests with full-query recovery. Its squeeze includes the saturated endpoint
1, so it requires no extrapolation of an interior inverse formula.
`QuantumTailLinearModels` first proves γ→0 at actual linear test budgets
and obtains physical parallel-error envelopes from Main2. It proves the
actual limits M_parallel/n→r(a) and M_SOS/n→r(a/2), including their critical
and saturated ranges.

`QuantumTailLinearUnrestricted` proves the literal unrestricted interval
[r(a/2),r(a)] for every convergent cofinal subsequence. It also exposes the
actual unrestricted moderate interval [1/2,1/√2] without abstract bracket
premises. Together with the parallel/SOS moderate endpoints these cover
every entry of the displayed threshold table.

## Explicit symmetric bent function

`QuantumBentQuadratic` expands the symmetric quadratic form over ZMod 2
and identifies its polar matrix as I+11ᵀ. `QuantumBentPolar` proves
nondegeneracy in every even dimension and the exact sign derivative.
`QuantumBentCounting` proves that this quadratic form is literally
`choose(trueBitCount x,2)` modulo two. Thus the example is the manuscript's
symmetric Boolean function, not an unspecified or different bent function.
`QuantumBentAutocorrelation` proves that every nonzero derivative is
balanced by factorizing the actual uniform product distribution, and proves
the flat Walsh spectrum by finite Fourier inversion.

`QuantumBentExample` exposes the actual Boolean truth table and proves its
sign convention, autocorrelation δ at zero, Fourier square 1/N at every
character, and κ=1. `QuantumBentParallel` proves the displayed finite bound
`(1−√α)/2≤parallelAverageError` using the actual canonical model and checked
transfer to physical simultaneous-query algorithms. The cited adaptive
Hamming-weight recovery algorithm is a separate external result and is not
claimed as proved by these algebraic modules.
`QuantumBentBudget` checks the literal budget
q=floor(n/2+n^(5/12)), proves retained fraction→1/2, and proves that, for
every δ>0, the actual parallel uniform-input error in every sufficiently
large even dimension is at least (1−1/√2)/2−δ.

## Integration boundary

The stable probability endpoints include `QuantumProbabilityHighProbability`,
`QuantumProbabilityKappaConcentration`, `QuantumTailBudgets`,
`QuantumProbabilityCentralLimit`, and `QuantumProbabilityNormalProperties`.
`QuantumProbabilityDimensions` proves the matrix/probability bridge
`missingFraction n q = binomialTail n q` for every n,q, as well as equality of
the matrix and probability definitions of the Fourier fourth moment.

Main quantum and measurement results are assembled in the shared root map;
the probability modules alone do not claim those physical conclusions.
The unrestricted and SOS threshold results just listed do import the actual
proved quantum/SOS finite bounds. Main1 is assembled using the separately
proved geometric/parity argument; the probability block does not substitute
an assumed central-limit statement or assumed main theorem for it.
The complete threshold table, including the inverse rate and saturated
linear limits, has the actual endpoints described above. The cited adaptive
Hamming-weight algorithm remains external; the exact one-missing-character
error formulas belong to the separate query-model block.
