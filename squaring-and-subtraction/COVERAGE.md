# Statement map

The [manuscript](paper/main.tex) and [snapshot](paper/snapshot.json) fix the numbering. All targets are in the AMC namespace in [Solution.lean](Solution.lean).

A chain starts at 1 for free, then appends sums or products with both operands among earlier entries. Only the finite initial segment through the last operation is used. Minimal lengths are defined by natural minimization, with the unused default 0 for unreachable values. Every positive integer is reachable. The signed program for τ permits subtraction and arbitrary integer intermediate values.

The stable length is the infimum of natural offsets. For n ≥ 2, power_size with t = 0 bounds the length after j squarings below by j, so taking the natural difference loses nothing. The stable defect set uses the equivalent definition by stable representatives. A natural-index atTop assertion means that a property holds for every sufficiently large index.

| Statement | Target | Scope |
| --- | --- | --- |
| Section 1 | stable_length, stable_minima | Permanent attainment and the stable representatives of minimum defect. |
| Theorem 1.1 | closure_identity, initial_segments, global_type | Both closures, disjoint translates, first derived set and all six order-type conclusions. |
| Section 2 | deletion, stable_extension | The derived set for padded defects and stability after the long squaring extension followed by addition of 1. |
| Theorem 1.2 | polynomial_dichotomy | The full ordinary-length dichotomy for monic integer polynomials of positive degree. The target includes eventual positivity, so using toNat on an evaluation does not change the result. |
| Introduction and Section 5 | quartic_separation, seven_ones | Divergence before squaring and bounded overhead afterwards. For the seven-bit result the proof uses the monic reciprocal of F. The binary population count is the sum of the base-two digits. |
| Theorem 1.3 | persistent_gains | Arbitrarily high exact savings attained by unboundedly many distinct integers. |
| Theorem 1.3 and Section 5 | first_bounded_offset, unbounded_horizon | For any J ≥ 0 one can arrange that the first bounded offset is at J+1. The minimum need not yet have been attained at any step through J, even with arbitrarily large saving at the next step. |
| Theorem 1.4 | subtraction_gap | Divergence of the additive saving on the specified sequence, without a rate. |
| Theorem 1.2 | finite_horizon, stabilizing_index | For any finite J with coefficientwise nonnegative terminal dyadic power, the minimum offset through step J and its first attaining index are eventually constant. Every index attaining the full stable minimum is eventually at least ν(p), uniformly over these indices. |
| Theorem 1.2 and Section 8 | below_leading, stable_separation | Stable divergence when p(T) lies below its leading term. Even a stable cost ≤ t+C forces an existential uniform logarithmic gap below any fixed base raised to 2^t. |
| Theorem 1.3 | strict_gain, uniform_upper | The middle strict comparison pointwise and the upper estimate with leading constant one, uniformly for the full length. The one-step comparison uses integers because a square can cost more. |
| Theorem 1.4 and Section 7 | bounded_simulation, selected_outputs | At bounded excess over log log n, slope three with an unspecified additive constant. One chain can retain any fixed number of specified register magnitudes, omitting zero. |
| Section 7 | polynomial_upper, single_subtraction | Any fixed integer polynomial at the tower in at most 3t + O(1), with absolute value and the zero convention. The cost of U−V is at most (ℓ(U)+1)(6⌊log V⌋+12). |
| Theorem 1.3 | one_step_rate | Lower bound with constant 1/16384 for every sufficiently large real cutoff, with seven ones in the square. |
| Section 4 and Theorem 1.4 | typical_monic_rate, typical_subtraction_rate | Rate with constant 1/65536 for every height in [X,2X] outside a set of size at most √X. |
| Theorem 1.4 | effective_simulation | Full signed simulation bound with constants 3 and 164. |
| Section 4 | bounded_horizon | For any fixed excess, testing the stable bound for sufficiently late tower values requires only one fixed power. |
| Theorem 1.2 | stable_dichotomy | Full stable dichotomy. In the bounded case the first minimizing index j is eventually fixed, and the dyadic power at j has nonnegative coefficients. This implies j ≥ ν(p). |

## Proof differences

Bound, Projection and Compression use prefix maxima and a limit in a finite-dimensional cube in place of enumerating templates. Logarithms turn multiplication into addition. Up to an error of one in the binary logarithm, a sum copies its larger operand. In the limit each output admits a chain of products and copies beyond a fixed initial segment. This multiplicative shadow is no larger than the original.

Align and Pump avoid estimates for linear forms in logarithms for the ordinary case. A power of two attained exactly in the shadow has normalized exponent among finitely many limiting values. Their dyadic denominators have a common bound. A long squaring run with no interior operand used later therefore ends at a power of a common base shared with the input tower. Stretch replays the suffix as a polynomial with nonnegative integer coefficients. The common base exceeds the sum of the coefficient bounds. Matching at this base identifies the polynomials, so arbitrarily extending the run preserves the overhead.

Obstruction also gives a direct digit proof for the quartics. Constant and Recover extract the constant term of a shifted quartic by evaluating a short suffix modulo the power of two at its cut. Charging only the small prefix registers bounds its cost. Gains obtains infinitely recurring gains by a finite pigeonhole argument, without assuming eventual constancy of the stable offsets. Letters through Horizon prove the delayed-drop construction by summing over words on seven letters and dominating the negative terms explicitly.

StableScale uses the compactness obstruction again. If n reaches its stable minimum after j squarings, padding its chain to length t+C+j gives normalized logarithm (log n)/2^(t+C), independently of j. A sequence approaching the forbidden endpoint from below would contradict the projection lemma. FiniteHorizon applies ordinary pumping to the least step recurring at the final cost through a fixed horizon.

The [Stabilize](Proofs/Stabilize) modules prove the bound on horizons independently of estimates for linear forms in logarithms. Suppose the test at excess C passes at arbitrarily large heights t and squaring indices h, but fails one step earlier. In each ordered chain of length t+C+h only a bounded number of steps differ from squaring. A free ultrafilter fixes the finite choices and selects a cut at d = t+L for a fixed L. Each exceptional step after the cut has distance from the cut tending to infinity.

Write X for the cut register. The normalized binary logarithm of each later register has a leading term given by a nonnegative rational multiple of the normalized logarithm of X. The remaining term is approximated by the normalized logarithm of a positive integer residual, even after magnifying by any fixed power of the tower at the cut. For a product the residuals multiply. For a sum with equal leading exponents they add. For a strict inequality the smaller operand is negligible at every such magnification. Every bounded magnified residual converges to a dyadic multiple of a logarithm of an integer. When the leading term is exact, the proof constructs a square root by deleting one step and replaying the suffix multiplicatively.

Clearing the denominator reduces strict inequality at the output to X^A < p(T_t)^B for fixed natural A and positive B. The limit and separation below towers imply T_t^(B deg p) ≤ X^A. Prefix selects a quiet interval within bounded distance of the cut. Its replay writes X^A as a polynomial with nonnegative coefficients in T_(t−j), with j fixed and coefficients bounded by the square root of that base. The first differing coefficient then forces a positive integer limit for a magnified natural log gap. Conversion of bases would make the exponential of a positive integer an integer. Exp rules this out by integration by parts. Hence the output admits the shortened chain, a contradiction. Ordinary pumping at the least recurring stable offset now gives the claimed first index.

Radix, Estimate and Upper precompute a shared table of scaled digits. A block of m digits then costs m+2 operations. For fixed m and sufficiently large X the budget is at most (1+15/m) log X / log log X. In Single, every register a is accompanied by a−1 and the positive part of a−V. The only fresh binary expansions needed have value less than the square of the next power of two above V.

Simulation treats signed histories as an indexed family. At each stage a subring of integer functions contains the peak M, all bounded masks and all registers requested so far. Its elements are bounded by fixed powers of M. Every finite list of magnitudes is available in one positive chain at cost at most three times the current clock plus a list-dependent constant. The large peak convention starts at 2. Allowance bounds the number of exceptions to squaring this peak under the hypothesis on the signed excess.

To pass a run of u squarings, adjoin X = M^(2^u). For a finite list of expressions, fix a cap K large enough for all coefficients and unit borrows. The old ring contains V = M^(2^min(K,u)). Compute X−V by iterating d ↦ d(d+2V)+(V²−V) from zero, at three operations per remaining square. Recover X by one addition. Short runs have X=V. In a long run, the opposite-sign case of Horner evaluation reduces to (X−V)+(V−|a|)+X(|b|−1) for |a+Xb| when b is nonzero. Splitting runs at requested intermediate positions preserves the total clock. Fixed signed polynomials follow from one such ring extension.

The quantitative proof in Proofs/Cost is shared with the same author's
companion development for *Addition–Multiplication Chains for Polynomial
Values and Powers*. Both directories are self-contained. Group chains
by the nonsquaring operations in their ordered representation. The
supporting linear functionals of a normalized sum involve two operand
weights and one scale. Compare one test to the mean of several witnesses
and a projection in which all unfixed weights are zero. The same
projection at an earlier height represents an integer. The later errors
are too small for it to differ from the required leading power of two.
This gives a long run ending at a power of two and contradicts a long
block of ones forced by a negative coefficient. See the companion README
for the finite count. SevenRate uses that count for the reciprocal quartic.
TypicalRate applies it to arbitrary monic polynomials and in particular
to X−1.

Proofs/Effective supplies the explicit simulation bound. A signed
expression has separate degree and coefficient-norm budgets. Extracting
a univariate polynomial in the last tower variable gives a second
polynomial over the naturals bounding coefficient norms. Horner evaluation
passes a borrow of at most one. For each long tower X, first store X and
X−V, where V is a smaller power of the previous peak covering all digit
magnitudes. The earlier evaluation procedure then handles V plus a signed
digit. Short towers are absorbed in the previous budget. The number of
stages is at most four times the number of exceptions plus the number
of requested registers. The explicit estimates give slope three and
the inner exponent 164 times the excess.

## Limits

The lower rate at every sufficiently large height in Theorem 1.4 and the remaining effective, circuit-size and counting results are not certified. The proof does not formalize Matveev's or Handelman's theorem.
