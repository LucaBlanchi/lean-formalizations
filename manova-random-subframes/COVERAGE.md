# Statement map

The [manuscript](paper/main.tex) fixes the numbering. The twenty-three public targets are in the ManovaMoments namespace of [Solution.lean](Solution.lean). Matrices have complex entries, with arbitrary finite column and row types of cardinalities n and m. The inputs called F use the paper’s scaling.

| Paper | Target | Content |
| --- | --- | --- |
| §1 | manova_unique | Existence and uniqueness of the centered moment sequence defined by the MANOVA quadratic. |
| §1 | unique_benchmark | Existence and uniqueness of the real resolvent benchmark at positive signal-to-noise ratio. |
| Theorem 1 | error_lower_bound | Mean square error at least the benchmark under the energy constraint. |
| Theorem 1 | capacity_upper_bound | Expected log determinant at most the benchmark under the same constraint. |
| Theorem 2 | centered_moments | Centered moment inequality with absolute constant 102, all orders, all independent sampling probabilities. |
| Theorem 2 | fourth_error | Exact fourth-order discrepancy. |
| Theorem 2 | sharp_example | An n-dimensional union of two bases with fourth coherence 1/n and discrepancy 1/(128n). |
| Proof of Theorem 2 | alternating_moments | Quantitative bound for every zero-diagonal complex contraction, without the projection hypothesis. |
| Lemma 3 | singular_rigidity | Sum of squared singular-value deviations at most n times the error gap and an explicit parameter-dependent constant. |
| Theorem 1 | full_rigidity | Full row-space and singular defect bounded by the error gap with explicit dimension-independent coefficient. |
| Theorem 1 | uniform_rigidity | Dimension-independent upper and lower comparison on compact parameter boxes for both gaps under independent sampling. |
| Theorem 1 | optimal_order | Lower bound for every full-row-rank complex frame with unit columns, and existence of a single real frame attaining the order 1/n for both gaps simultaneously. |
| Theorem 1 | fixed_size | Two-sided comparison at fixed sample size k, with explicit additive error at most 24(1+R)/(δn) for each gap. |
| §1 | density_formula | Normalization of the MANOVA density and its two atoms. The integral formulas for the error, capacity and every centered moment agree with the algebraic specification. |
| §6 | power_reference | Existence and uniqueness of the positive root for any nonnegative power law with positive probability of nonzero power. |
| Theorem 7 | power_capacity | Capacity bound and explicit lower bound on its deficit in terms of singular values for powers with finite logarithmic moment. |
| Proposition 8 | power_error | Mean square error bound for arbitrary nonnegative iid powers under the tightness condition, with no moment assumption. |
| Theorem 7 | power_lower_rigidity | Full defect bounded by the capacity gap for nonconstant powers with finite logarithmic moment, at each fixed aspect ratio. |
| Theorem 7 | power_upper_rigidity | Reverse bound for bounded powers at each fixed aspect ratio. |
| Theorem 7 | power_unbounded_rigidity | Reverse estimate up to an arbitrarily small additive constant with no boundedness hypothesis, at each fixed aspect ratio. |
| Theorem 7 | power_uniform_lower | Lower comparison uniform on compact intervals of aspect ratios, for any fixed nonconstant law with finite logarithmic moment. |
| Theorem 7 | power_uniform_upper | Uniform upper comparison with arbitrarily small additive error, including zero error for bounded powers. |
| Theorem 7 | power_limit | Equivalence of convergence to zero of the gap and the defect, allowing variable dimensions and aspect ratios. |

## Normalizations

The matrix condition Tight says that γFF* = I and every diagonal entry of F*F equals one. Taking traces gives γ = m/n, proved in Tight.aspect. The diagonal mask selects the sampled columns, independently with probability p.

For the centered reference sequence a, IsMANOVA forms the uncentered moments by the binomial theorem and takes w = γ times the generating series with its constant term removed. It requires w(0) = 0 and w(1+w) = X(γ+w)(p+w), with X = −u in §1. The proof constructs this sequence from an explicit three-term recurrence and proves uniqueness in formal power series. In the error estimate, e = 1 − M* satisfies e(1−pe) = ρ(1−pe/γ)(1−e). The reference log determinant is given in closed form by logLaw. Its derivative along this parametrization is proved in ManovaLog. The function sigmaLaw is the integral against both atoms and the density in §1. Its endpoints are arcMid ± radius, the expanded form of the squared sums and differences of square roots. The numerator arc is the square root of the difference of two squares. nuLaw implements the dimension correction.

In erasure the scaled matrix B = √ρ F has n columns. Inactive coordinates enter the inverse as an identity block and the outer mask omits exactly their traces. In capacity the determinant is on the receive space, which has the same nontrivial squared singular values as the active Gram matrix. Both normalizations use np.

## Proof differences

**Moments.** Expect through Energy prove finite-cube variance and fourth-moment inequalities and use rank-one updates to bound the trace of the alternating resolvent. Fourier and Alternating extract coefficients by finite geometric sums. Jacobi through Law reduce compressed powers to alternating words, identify the reference quadratic and prove the inverse binomial change of variables injective. The exact fourth moment and the Fourier-basis example are proved directly. This avoids transport estimates for the moment theorem.

**Mean square error.** Ridge through Erasure complete squares before averaging the two outcomes of one bit. With T the expected inverse and t its normalized trace, the test matrix is 2t(tI+T)⁻¹B. This bypasses the matrix square root. Spectrum through CapBound compare derivatives of the log determinant in the e parametrization.

**Singular values.** Rows through Rigidity vary the test in the eigenbasis of FF*. The proof works with scalar diagonal entries of the conjugate of T and gives an explicit coefficient rigidConstant. Compact bounds used in the full estimate appear later in Compact.

**Full defect.** The function subframeLoss is n D(F). Projection through Steady derive the lower estimate via a first-order Boolean Bessel inequality for diagonal leave-one-out resolvents. Their first Fourier coefficients dominate the squared entries of the mean inverse. The mean resolvent equation recovers the original projection up to a controlled Frobenius error. Variational through Lower compare each frame to its polar normalization by reflecting about the midpoint and reusing a fixed least-squares decoder, in place of differentiating along a great circle.

**Two-sided comparison.** Density through Upper prove transport along the real characteristic, including the derivative of the Bernoulli weights. The generator acts on one diagonal and one off-diagonal statistic. Compact bounds both coefficients on closed parameter boxes, including the limit of zero signal-to-noise ratio for the upper estimate divided by this ratio. Ratio and TwoSided transfer the comparison to capacity via the Cauchy mean value theorem on the whole interval and on its upper half.

**Optimal order.** EnergyFloor through OptimalReal give an alternative deterministic proof. Use the real Hartley transform on the cyclic group. At each step select a row whose contribution to the linearized defect is nonpositive. This is possible by summing over unused rows. The fourth-power remainder and the squared diagonal cost sum to an absolute constant over all steps. Normalize the resulting columns, using any real unit vector in the zero case. A decoder comparison controls the error caused by this normalization. The same witness works for all parameters in the box.

**Fixed-size sampling.** Drop through PairPay bound every two-column interaction by a sum of two directed charges. The identity H D H + V = H for the leverage matrix H and mask D controls the row budgets. Subsets through Decondition use double counting on consecutive layers of the Boolean cube, a discrete Taylor estimate and the variance of the number of active columns. Fixed compares each of the two statistics directly to its independent-sampling counterpart, without requiring full row rank for this last step.

**Law identification.** Semicircle through LawDensity prove the integral formulas directly. The antiderivative of arc divided by a shifted coordinate uses two arccosine terms. The endpoint arguments permit an edge at 0 or 1. This gives the quadratic by elementary integration. Differentiating the logarithmic statistic under the integral sign gives the capacity formula. For the moment equation, a power series is identified by its successive divided remainders along the negative real axis. Continuity at zero of every such remainder follows from dominated differentiation.

**Independent powers.** ProductMean through PowerRoot work on the product measure of a Borel probability on the nonnegative reals. The parameter h is γ/(γ+b). An affine interpolation after division by the product of the tilt factors gives the normalized determinant mean. Tangency of the logarithm gives a stronger bound with singular defect coefficient (b/(γ+b))²/4, also valid for rank-deficient frames. Strict crossing for y = hb proves existence and uniqueness. PowerEnvelope through PowerMmse prove the mean square error inequality by a supporting line with a nonnegative rational remainder and integrate over one coordinate at a time.

**Rigidity for independent powers.** TensorBound through PowerRigidity give the two directions with a constant independent of the frame and of dimension at fixed γ. For the lower bound a soft split with weights (1 ± dZ)/2 produces equiprobable positive levels. Factoring out the lower level gives an invertible left change of frame, preserving the row projection. Its energy normalization decreases the effective contrast, so the Bernoulli lower bound controls the projection term. Together with singular rigidity this avoids the comparison along a great circle. For the upper bound the chord over two levels dominates the loss after integrating each coordinate. TailSlope through UnboundedPower control extrapolation beyond the upper level with an integrable tail penalty weighted by the individual column energies. Dominated convergence gives the positive-tolerance estimate. Combined with the lower bound and nonnegativity this implies the stated equivalence for sequences at a fixed ratio, without a finite first moment.

**Uniformity in the aspect ratio.** RootGraph proves compactness of the graph of (γ,y) for δ ≤ γ ≤ 1−δ using dominated convergence. The equation excludes y = 0 and y = γ. Consequently b = γy/(γ−y) is continuous there. GraphData and Contrast control the second moment in the soft split and the resulting positive contrast on this graph. UniformLower applies the Bernoulli result on a single compact parameter box. UniformTail and UniformUpper use a common integrable upper bound supported beyond a fixed cutoff. UniformLimit then proves the convergence criterion for arbitrary sequences of matrix sizes. The hypothesis on the mass away from each point is the nonconstant-law assumption.

## Remaining scope

For random powers, the Fourier attainment statement and the counterexample for nontight frames are outside scope. The bias expansion and the remaining applications in the paper have not been formalized. These checks do not certify every statement of the manuscript.
