# Verified scope

Numbering follows the bundled [manuscript](paper/main.tex). The project proves the composition and extraction results, the transitive case, Fourier norm stabilization, and both exact and vanishing-error sum-of-squares separations. It covers selected parts of the paper.

## Conventions

- A finite type indexes the bits. A query applies the sign of each addressed bit to an orthogonal sector, with the remaining space idle. The sectors may change between queries. All coordinates, gates and projections are real. This is the real phase-query description in §2. Identifying this with arbitrary complex bit queries uses realification, the answer-flip eigenbasis and extension by idle workspace. These changes of presentation are not additional Lean claims. A decision ends with a real orthogonal involution as sign observable.
- The minimum costs are natural infima. Their defining sets are proved nonempty by synthesizing input-dependent rotations. The error curve is defined by a real infimum, without assuming that optimal algorithms exist. A cube polynomial of degree below d belongs to the real span of products of fewer than d coordinate signs, with repetitions allowed.
- Exact two-sided sums of squares represent both output indicators pointwise by squared lengths of real polynomial vectors. Complex coordinates can be split into real and imaginary parts. All costs use arbitrary finite workspaces.

## Results in Solution.lean

| Paper | Target | Content |
|---|---|---|
| Theorem 2 | extraction, cancellation | Fixed isometries and all compressed matrix elements with T−d queries, including vanishing for T below d. |
| §3 | costs, threshold | Attainment, exact phase at zero error, interference identity and the minimum over errors. |
| Theorem 3 | xor_inequalities | Two-sided bounds for disjoint XOR. |
| Corollary 4 | parity_costs, parity_errors | Exact increase for any parity block and equality of error curves for even blocks. |
| Theorem 1 and §3 | additive_block, additive_phase_block | Both characterizations by threshold degree and exact phase cost. |
| §3.1 | approximate_bound | For any lower bound d on approximate degree. The hypothesis uses sign error 1−2δ, equivalent to indicator error 1/2−δ under the affine change between 0/1 and signs. |
| Proposition 5 | transitive_case | Nonconstant transitive blocks with matching costs are parity up to complementation. |
| Proof of Theorem 7 | phase_limit | The sharp 2n−1 upper bound for exact phases, attained by AND. |
| Proposition 8 | exact_separation | Exact quantum and two-sided sum-of-squares costs for AND XOR parity. |
| Theorem 7 | fourier_stable, fourier_sharp | The sharp threshold 2n−1, including a sign witnessing a norm drop at each earlier level from n onward. |
| Proof of Corollary 9 | balanced_squares | The finite reduction from the worst-case error problem on half as many bits. |
| Lemma 10 | code_bounds, leakage_bound | Bounds on unrestricted error and a lower bound for polynomial accepting amplitudes. The parameter l is d−m, the largest number of accessible characters in a coset. |
| Theorem 11 | code_gap, error_exponent | Explicit finite bounds and the limiting exponent with polynomially described functions. |

## Proof differences

Extraction uses a moving boundary in the degree filtration instead of a sorting argument. In the auxiliary register, weights are square roots of absolute masses. Each query is split between low-degree and complementary sectors. Moving the boundary by one costs a single query because the required active sectors transported to the same time are mutually orthogonal. At the final boundary, testing with the signed weight kills the remaining low-degree discrepancy. The construction is in Bands, Frontier, Degree, Split and Extraction.

Duality uses separation of a strict sign cone or an open uniform ball. For transitivity the proof isolates the last active query. Every one-coordinate twist then has lower degree. A dual functional saturates on every translate of the sign, forcing parity up to a global sign. The all-sign construction uses a coherent switch recursively, saving one query at the last bit.

**Fourier tests.** FourierBound is the upper-bound predicate on the norm, using the normalized Walsh coefficients, contractions on one real workspace and unit endpoint vectors. supportWord records the parity of the non-idle addresses. At levels at least n all characters occur. Probe.duality shows that the tests can be parametrized by signed measures on the cube, including the normalization of endpoints. Probe.test_state proves the contraction bound on matrix elements. For a strict drop we bypass the converse direction of Lemma 6 and the external characterization theorem. Write N = 2ᵃ. Give every input of AND mass one, except the all-ones input which has mass −1/(N−1). The resulting form on polynomials of degree below a is positive semidefinite. Corona realizes it on Euclidean space by an explicit linear correction. Reflections implement multiplication by variables up to the middle of the product. Splitting a word in half realizes all moments through length 2a−2. Tensoring the test with parity shifts the obstruction by the size of the parity block. The upper bound follows from phase synthesis. The varying index type in fourier_sharp has exactly n members.

**Vanishing error.** Code.tail is the fraction of all subsets of an n-element set having more than q elements, hence the strict binomial tail. Code.test checks the parity constraints in a list represented as a finite set. Every member is a mask on a coordinates. At most a masks are needed, so the description has at most a² bits apart from the lengths. In error_exponent the parameter b is half the parity length, namely 2q−n, twice the deviation used in the paper. The result gives exact two-sided sums of squares, strict positivity of the quantum error, and convergence of the log error divided by the log tail to two.

Instead of controlling a positive fraction of every coset, Generator controls the number of uncovered cosets. This suffices because the loss in the lower bound is only polynomial. With p the reduced tail, 16a times the high tail at most p² suffices for the greedy construction. The error lies between p²/(8a)² and 4p². TailBound and TailLog compare successive binomial masses and telescope, avoiding Stirling’s formula. GapLimit transfers both estimates to the original budget.

## Exclusions

No claims here about the Fano example, block substitution into every input bit, the full converse of Lemma 6, the quantitative norm formula after Theorem 7, or the external asymptotic result used in Corollary 9. Lemma 10 is used through the displayed bounds for unrestricted error. The construction uses a batch of characters but does not define a separate parallel optimum, nor prove the general covering-radius formula.
