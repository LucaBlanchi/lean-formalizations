# Verified scope

Numbering follows the bundled [manuscript](paper/main.tex). The forty public targets in [Solution.lean](Solution.lean) cover the eleven numbered results and additional claims listed below.

## Conventions

- A finite type indexes the bits. A real query applies signs on mutually orthogonal sectors. Their orthogonal complement is idle. Complex circuits use arbitrary complex-linear gates preserving the real part of the Hermitian product. Complex linearity gives preservation of its imaginary part by testing against i times the first vector. BitCircuit uses an explicit Boolean answer register and an address for each basis index of the other registers. A query XORs the bit at that address into the answer register. An idle address means no change.
- A binary measurement uses an involutory unitary observable. Its two projections are (I ± M)/2. Measurement proves the decomposition, orthogonality and the formula for the squared lengths. A parallel query batch has a fixed list of addresses on each basis vector, with arbitrary initial state and final observable. Repeated addresses cancel in pairs.
- Minimum costs use natural infima. Idle queries allow padding to any larger budget. Error curves use real infima, without assuming that optimal algorithms exist. A cube polynomial of degree below d belongs to the span of products of fewer than d coordinate signs, with repetitions allowed. Both output indicators are required in the exact sums-of-squares model.
- Local proof comparisons are separate from Palomar registration. The code is self-contained with the pinned Mathlib dependency.

## Results in Solution.lean

| Paper | Target | Content |
|---|---|---|
| §2 | bit_queries, bit_readout | Equivalence of the bit, complex phase and real sector models, and readout by squared projection length. |
| Theorem 2 | bit_extraction, bit_cancellation | Full complex matrix coefficients for circuits with a Boolean answer register. |
| Theorem 2 | extraction, cancellation | Fixed isometries and all compressed matrix elements with T−d queries, including vanishing for T below d. |
| §3 | costs, threshold | Attainment, exact phase at zero error, interference identity and the minimum over errors. |
| Theorem 3 | xor_inequalities | Two-sided bounds for disjoint XOR. |
| Corollary 4 | parity_costs, parity_errors | Exact increase for any parity block and equality of error curves for even blocks. |
| Theorem 1 and §3 | additive_block, additive_phase_block | Both characterizations by threshold degree and exact phase cost. |
| §3.1 | approximate_bound | For any lower bound d on approximate degree. The hypothesis uses sign error 1−2δ, equivalent to indicator error 1/2−δ under the affine change between 0/1 and signs. |
| Proposition 5 | transitive_case | Nonconstant transitive blocks with matching costs are parity up to complementation. |
| §4.1 | fano_blocks, fano_five | Any surjective selector, with k additional parity bits. Matching costs of 9+k and no parity projection at that degree. The k=1 instance adds five ordinary queries universally. |
| §4.2 | block_substitution, multiplicative_blocks | Exact product law under the matching-degree hypotheses. Separate characterizations of universal decision and amplitude multipliers for nonconstant blocks. Multipliers are natural numbers, as forced by the one-bit identity. |
| Lemma 6 | fourier_ball | For every level, including zero, equivalence with real circuit elements, exactly real complex phase elements and real parts of complex bit-circuit elements. |
| Proof of Theorem 7 | phase_limit | The sharp 2n−1 upper bound for exact phases, attained by AND. |
| Proposition 8 | exact_separation | Exact quantum and two-sided sum-of-squares costs for AND XOR parity. |
| Theorem 7 | fourier_stable, fourier_sharp | The sharp threshold 2n−1, including a sign witnessing a norm drop at each earlier level from n onward. |
| §5 | fourier_maximum, two_bit_norm, single_point | At every even level at least n, the maximum equals the reciprocal of the optimal worst bias. The two-bit value is 5/4. The point indicator has the stated n−1-query error. |
| §6 | parallel_squares | Explicit address lists, complex polynomial squares, and SOS ≤ adaptive ≤ parallel error at every budget. |
| Corollary 9 | sos_asymptotic | Maximum over all functions on Fin n under the exact SOS cutoff. Uniform two-sided bounds for every positive error up to a fixed cutoff below 1/10. |
| Proof of Corollary 9 | balanced_squares | The finite reduction from the worst-case error problem on half as many bits. |
| Lemma 10 | code_bounds, leakage_bound | Bounds on unrestricted error and a lower bound for polynomial accepting amplitudes. The parameter l is d−m, the largest number of accessible characters in a coset. |
| Lemma 10 | code_errors, one_missing, code_radius | The entire chain of bounds, the shared error at m=1, and all three exact costs from the covering radius, including the trivial code. |
| §6.1 | and_parities, and_odd_parities | Arbitrary positive block lengths with common cost equal to the sum of their half-lengths rounded up. Exact error at one query below that cost when every block has odd length. |
| Proof of Theorem 11 | sharp_code_gap | Finite bounds λ²/(32a) and λ²/(λ²+(1−λ)²), with the manuscript’s constants. |
| Theorem 11 | code_gap, error_exponent | Explicit finite bounds and the limiting exponent with polynomially described functions. |

## Proof differences

**Circuit models.** Coordinate routes an arbitrary real sector decomposition into a fixed address basis. The routing unitary comes from equality of Gram matrices. Complex realification doubles the real coordinate space. To lift a real compression back to a complex-linear one, ComplexEmbedding pairs the realifications of z and −iz with a factor 1/√2. BitOracle conjugates the answer XOR by a Hadamard. Physical transports the compressed coefficients and Fourier characterization through these simulations.

**Extraction.** The proof uses a moving boundary in the degree filtration instead of a sorting argument. In the auxiliary register, weights are square roots of absolute masses. Each query is split between low-degree and complementary sectors. Moving the boundary by one costs a single query because the required active sectors transported to the same time are mutually orthogonal. At the final boundary, testing with the signed weight kills the remaining low-degree discrepancy. The construction is in Bands, Frontier, Degree, Split and Extraction.

Duality uses separation of a strict sign cone or an open uniform ball. For transitivity the proof isolates the last active query. Every one-coordinate twist then has lower degree. A dual functional saturates on every translate of the sign, forcing parity up to a global sign. The all-sign construction uses a coherent switch recursively, saving one query at the last bit.

**Fano plane.** The selector circuit uses a swap with opposite eigenspaces for the two members of a pair. It erases its three control bits after the selected data queries. The witness is supported on inputs having identical parity on all lines. Each low-degree monomial misses a selector or a whole line. Flipping the omitted selector or line negates the target on this support. A projection to full parity would force the current selector and line addresses to be bijective onto the new variables, by flipping any omitted variable. This makes all lines attainable, forcing all seven point labels to be distinct.

**Block substitution.** A coherent computation of the inner phase can be routed to each active block. For the degree bound, averaging a monomial under the product of conditional inner dual distributions leaves dependence only on blocks having at least d factors. Testing a purported universal decision multiplier on one bit and two-bit parity then using the XOR lower bound forces an exact one-query phase. For amplitude multipliers the second test is AND on two bits.

**Fourier tests.** FourierBound is the upper-bound predicate on the norm, using the normalized Walsh coefficients, contractions on one real workspace and unit endpoint vectors. supportWord records the parity of the non-idle addresses. At levels at least n all characters occur. Probe.duality shows that the tests can be parametrized by signed measures on the cube, including the normalization of endpoints. Probe.test_state proves the contraction bound on matrix elements. For a strict drop we bypass the converse direction of Lemma 6 and the external characterization theorem. Write N = 2ᵃ. Give every input of AND mass one, except the all-ones input which has mass −1/(N−1). The resulting form on polynomials of degree below a is positive semidefinite. Corona realizes it on Euclidean space by an explicit linear correction. Reflections implement multiplication by variables up to the middle of the product. Splitting a word in half realizes all moments through length 2a−2. Tensoring the test with parity shifts the obstruction by the size of the parity block. The upper bound follows from phase synthesis. The varying index type in fourier_sharp has exactly n members.

**Converse and maximum.** The Moment modules describe attainable Gram matrices as a flow, with the target outer product bounded by the terminal Gram matrix. A weighted trace slice makes the separation compact. If a target is infeasible, the separating quadratic forms factor into contractions between adjacent time layers. A shift with padded endpoints realizes a violating Fourier test. Equal Gram matrices give the reverse circuit construction. This proof includes odd levels directly. Quantitative uses the sign of a test measure for one direction of the norm maximum and a scaled worst-case sign for the other. The argument passes to infima of decision errors.

**Uniform asymptotic.** Interrogation realizes an upper bound by the strict binomial tail. The lower bound restricts characters to even-weight words, where complementary masks agree. The Barrier modules select a subset of rows of an equal-norm tight frame by tracking the trace of the inverse of a positive gap matrix under rank-one updates. The compression estimate has separate forms near the center and for small tails. Chernoff, BinomialWindow and BinomialTilt supply both uniform exponential tail bounds and the necessary center estimate. RestrictedCost transfers the lower bound on half as many bits and attains the restricted maximum. No lower bound on the positive error as a function of n is required.

**Codes.** The projection estimate is proved through the leakage inequality on accepting amplitudes. The explicit batch algorithm and a two-outcome measurement attain the claimed upper bound. Complementing a mask converts the largest weight in a coset to a distance from the code. For AND of parities, a translation flips one bit per block. The code consists of unions of complete blocks. Balancing the weights in each block minimizes the largest weight. Odd lengths give a unique maximizer in that coset.

**Vanishing error.** Code.tail is the fraction of all subsets of an n-element set having more than q elements, hence the strict binomial tail. Code.test checks the parity constraints in a list represented as a finite set. Every member is a mask on a coordinates. At most a masks are needed, so the description has at most a² bits apart from the lengths. In error_exponent the parameter b is half the parity length, namely 2q−n, twice the deviation used in the paper. The result gives exact two-sided sums of squares, strict positivity of the quantum error, and convergence of the log error divided by the log tail to two.

The exponent proof uses a greedy construction controlling the number of uncovered cosets. This suffices for the limiting ratio. The separate strengthened finite result uses CosetPotential, CosetDensity and SharpGap. It minimizes the sum of exponentials of negative hit counts, excludes dependent shifts as well as shifts entering the forbidden set, and supplies at least λd/4 hits in each coset. The sufficient finite hypothesis is 16aη ≤ λ². TailBound and TailLog compare successive binomial masses and telescope, avoiding Stirling’s formula. GapLimit transfers the estimates to the original budget.

## Boundary

The separate external exact-query classification of all functions other than singletons and their complements is outside this project. Thus the specialization after Theorem 7 at q=n−1 for general n is covered by the singleton error, the general maximum identity and the complete two-bit case. The general upper bound at that exact rational value for all truth tables is not a target here. The other manuscript’s [statement map](../quantum-query-bounds/STATEMENTS.md) lists its separate proof of the one-missing-character proposition. Background comparisons with other published examples and the citation on the unrestricted maximum of SOS error are also outside this project.
