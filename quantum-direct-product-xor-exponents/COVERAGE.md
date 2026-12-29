# Statement map

Numbering follows [paper/main.tex](paper/main.tex), fixed by [paper/snapshot.json](paper/snapshot.json). The comparison namespace is `DirectProduct`. Each target below is stated separately in [Challenge.lean](Challenge.lean) and proved in [Solution.lean](Solution.lean).

| Source | Target | Content |
| --- | --- | --- |
| §3 | `hard_distribution` | General minimax theorem for systems of bounded success scores closed under products, permutations and finite uniform mixing, with a positive exponential baseline. |
| Theorem 1 | `search_limit` | Limits of the roots of optimal success under each i.i.d. prior and in the worst case. |
| Theorem 1 | `marginal_min` | Some fixed marginal attains the worst-case exponent at the given rate. |
| Theorem 1 | `search_formula` | The i.i.d. limit is the infimum of the one-letter quadratic price times the rate correction. |
| Theorem 1 | `search_minimum` | The minimum of the explicit infimum formulas over priors equals the worst-case limiting exponent. |
| Theorem 1 | `inverse_formula` | At every success target α in (0,1), least query costs divided by block size converge to the logarithmic quotient in (inverse) and its supremum over priors, respectively. Injective encoding is required here. |
| Theorem 2 | `xor_distributional` | Exact i.i.d. bias exponent with the query count rounded up. |
| Theorem 2 | `xor_transitive` | Transitivity gives equality of the entire finite-budget bias bounds and hence the same limit. |
| §1 model | `signed_measurement` | Interference is equivalent to measuring a sign after an ordinary circuit of the same query cost. |
| §1 support convention | `restrict_support` | Both matrix prices are unchanged when all zero-probability labels are removed. |
| Theorem 3 | `complementary_price` | Injectivity and the exact complementary-layer price at every discount in (0,1]. |
| Theorem 3 | `complementary_adversary` | Exact signed adversary value (n+1)/(b+1) for imbalance b = n−2h. |
| Theorem 3 | `complementary_xor` | Worst-case XOR limit, value zero below unit rate, b/n at unit rate and exact threshold for base one. |
| Theorem 4 | `subcritical_xor` | Strictly subcritical rates give exponential worst-case XOR decay for every signed problem. |

## Model

- X is a finite label type and enc maps labels to strings of Boolean coordinates. A true coordinate has phase −1. A query addresses an arbitrary input bit or idles on each workspace coordinate. All other operations are fixed real linear isometries on arbitrary finite workspaces. Theorems on the direct exponents even allow repeated encodings.
- Search accepts a relation with a nonempty answer set per label. Its success is computed from squared coordinates after a pure circuit. The model also permits finite uniform randomization. Bounds are sets closed downwards, with optimal values defined by suprema. For the inverse problem the cost is the least integer budget at which an actual protocol reaches the target.
- F takes values in {−1,1}. An interference protocol outputs the dot product of the states of two circuits of equal query count. `signed_measurement` proves that this is precisely the expected sign for a final coordinate measurement. Multiplying by the product of true signs gives the bias. `symmetric` only asks for transitivity by relabellings preserving F up to sign and implementable by signed coordinate substitutions. Signed coordinate permutations as in the paper suffice.
- All scalar and vector calculations are over the reals. The usual realification of complex circuits, dilation of general measurements and translation between randomization conventions are not additional Lean targets. The proof of the inverse formula uses the explicit supremum in the paper, without deriving its equivalence to every other convention for the Alberti adversary measure.
- A linear functional P on kernels acts as a quadratic form on rank-one kernels. The all-ones kernel gives the objective. Only the symmetric part of P matters. The coherent price in Lean is the square of G. The search price is S. Their constraints are stated pointwise on every test vector. Eliminating zero-weight labels takes a partial minimum along the discarded directions, which also handles singular forms.

## Proof differences

1. **Hard marginal.** Suppose each marginal allows a larger exponent. Cover the compact simplex by finitely many strict score inequalities, repeat the corresponding strategies to a common length and mix. This gives one block strategy beating the purported worst-case rate by uniform slack on every i.i.d. input law. Sample positions in a long word and pay for possible collisions from this slack. Recurse on the remaining letters. This avoids the entropy and supergradient argument.
2. **Pricing.** The dual is obtained by separating the prescribed Gram identity on a compact trace section. Positive kernels are factored using a matrix square root. Tensoring prices gives the upper bounds. The converse composes the discounted Gram identities directly. Equal Gram matrices are matched by a product of reflections.
3. **Transfer coefficients.** A feedback system realizes the geometric expansion. Each impulse response is an attainable amplitude with an idle failure register. A weighted squared-norm inequality and a bounded recurrence replace the infinite weighted sum. Tensor powers eliminate the fixed loss. Concatenation gives the supporting price by an elementary argument on pairs of real numbers.
4. **Endpoints.** Zero-rate search is handled separately. For XOR, if no positive coefficient is affordable, the first possible nonzero impulse is strictly beyond the budget and the exponent is zero. At an integral first positive budget the delayed impulse estimate is sharp. The interior argument allows any lower positive coefficient. The final rounding comparison loses only a fixed multiplicative factor.
5. **Thresholds.** The inverse formula uses an exact finite readout circuit and the pricing inequalities. Transitive symmetrization uses coherent superpositions over a finite family of valid relabellings.
6. **Complementary layers.** A label records the majority sign and a set of h exceptional positions in n coordinates, with n = b+2h and b > 0. Index j in responseAt counts the remaining pairs, so the paper's m₀ is responseAt b z h. The lower bound averages quadratic tests over centered differences of pairs, without assuming that prices are symmetric. For the upper bound we construct the two harmonic sectors from products of disjoint query differences. For each coordinate, reductions by exchanging the paired indices give invariant planes for the price loss. Their positivity and the spectral theorem give global contraction. Coordinate selectors prove that these generators span the full label space.
7. **Signed adversary.** We use the supremum of real Rayleigh quotients over self-adjoint operators H anticommuting with the target sign, under H − Xᵢ H Xᵢ ≤ 2I. Conjugation by the query gives the reverse inequality. Anticommutation makes the spectrum symmetric and expresses vanishing on pairs with equal output. The passage from complex Hermitian matrices to real ones is not a Lean target. In this setting a diagonal unitary commuting with the signs can make the test vector real, after which taking the real part preserves feasibility and the quotient.
8. **Threshold.** Centered pair averaging bounds every admissible operator. Differentiating the harmonic price at unit discount attains the bound. The global power lower envelope follows from a scalar logarithmic derivative. For arbitrary signs below threshold, a quadratic perturbation of a signed witness gives a feasible price with strictly favorable derivative under the squared-coordinate prior. Combined with the general XOR bound this gives a geometric estimate for every feasible bias, even without transitivity.

The general state-conversion formulation of §2, the assertion about every limiting minimizing type in §3, the critical and supercritical estimates of Theorem 4, the cubic correction and the remaining unlisted refinements are outside the verified scope.
