# Formal coverage of Counting Integer Matrices with Reducible Characteristic Polynomial

All statements and numbering, including §§8–9, refer to the [manuscript at `f37b0385521029e15fbc8e8356efa709004d95bc`](https://github.com/LucaBlanchi/lucablanchi.it/blob/f37b0385521029e15fbc8e8356efa709004d95bc/src/content/ai-math/reducible-integer-matrices.typ). Import `Complete` to inspect the results. Declarations below are in `Matrices` unless noted otherwise.

## Sections 1–7

Write D = n²−n+1. The entry box and Frobenius ball are encoded in `Region`. The finite family uses rational matrices with an integral witness for every entry, so each integral matrix occurs once. For the ball the integral entries must also satisfy the squared Frobenius bound. For T ≥ 0 this implies the coordinate bounds. The integer root criterion is explicit in `eigenvalueCount`. `reducibleCount` uses failure of irreducibility, equivalent for positive-degree monic characteristic polynomials to a nontrivial factorization.

| Section | Lean entry in `MainResults` | Semantic check |
|---|---|---|
| §1, Theorem 1 | `theorem_one`, `theorem_one_constant`, `theorem_one_quadratic` | For n ≥ 3 the reducible count is cTᴰ log T + O(Tᴰ), with O(Tᴰ) exceptions to the linear factor and full symmetric complement. For n ≥ 4 removing integer eigenvalues gives an asymptotic c₂T^(n²−2n+4) log T. Both coefficients are positive. |
| §1, Theorem 2 | `theorem_two` | For r ≥ 2 and positive degrees kᵢ summing to n, the count is Θ(T^(n²−Σᵢ<ⱼ kᵢkⱼ)(log T)^(r−1)). Both families have limiting full-product proportion one. |
| §2, Lemma 3 | `lemma_three` alias of `lattice_fiber` in `LatticeFiber` | A full lattice with normalized fundamental cell, linear map onto its range preserving the lattice, and one fiber over a projected lattice point. The slice constant is the volume of the unit ball in the range. |
| §4, Lemma 4 | `lemma_four` | k,m ≥ 2 and n=km, one monic irreducible raised to m, with the factor allowed to vary. The bound is O(T^(n²−2n+3) log T). |
| §5, Lemma 5 | `lemma_five` | The family counts pairs (A,W). `lowHeightIncidence` allows coprime factors even without irreducibility, a stronger upper bound. The (k−1,l−1) arguments undo the internal successor notation. The count below T^(kl−ε) is o(T^(n²−kl) log T) for fixed ε > 0. Eventual finiteness prevents a vacuous `Set.ncard`. |
| §6, Theorem 6 | `theorem_six`, `theorem_six_constant` | l=n−2 ≥ 2. Invariant probability on planes and intrinsic Euclidean section volume. The coefficient is 2nl times the plane constant and mean, divided by 2 precisely for l=2. `planeConstant_four_eq_zeta` gives 15/(2ζ(3)), hence 60v₁₂/ζ(3) for the four-dimensional ball. |
| §§6–7, height laws | `theorem_six`, `line_height_law` | Both CDFs range over all real x including the endpoints. The first uses incidences, counting both planes in the 2+2 case. The limiting uniform intervals are [0,2l] for planes and [0,n−1] for lines. The second includes probability of uniqueness and both unconditional and conditional counts for a rational eigenline. |
| §7, Lemma 7 | `lemma_seven` | All R > 0, s ≥ 1 and the half-open shell. Both signs of primitive vectors are counted, changing the implicit constants by a factor of two. This convention is compensated explicitly in the line coefficient. |

Theorem 2 counts a matrix once regardless of how its factors can be ordered. The two cases prescribe distinct irreducibles or arbitrary pairwise coprime monic factors. Theorem 1 also gives the limiting full-product proportion for the quadratic and complementary factors after excluding integer eigenvalues.

For the line coefficient the sphere measure is surface area. The target `quadratic_ball` counts matrices whose characteristic polynomial is the product of two distinct monic irreducibles over ℚ of degrees 2 and n−2. When n = 4, each matrix is counted once. For the quadratic coefficient the mean over the Grassmannian is taken with respect to invariant probability. The formulas for the ball use the Euclidean unit-ball volumes. The special four-dimensional count is also stated directly in `quadratic_remainder_ball_four`.

## Theorem 8 and the exceptional set

`Matrices/UpdatedResults.lean` proves `theorem_eight` for every n ≥ 3. The count has the same leading term and O(Tᴰ) remainder as the reducible count. The three further declarations in the table give the size of the difference. Here ε is arbitrary and positive.

`exceptionalCount` in `ExceptionalCounts` counts the complement of `FullSymmetric` inside the region, including reducible matrices. `exceptional_decomposition` explicitly proves that the difference from `reducibleCount` counts precisely the irreducible exceptions. The subtraction in the asymptotic statements takes place in ℝ.

`RationalFullGalois` uses integral lifts of the polynomials. In `JointGalois`, `jointField` is the rational splitting field of their product. `DistinctRoots` gives one jointly injective list of the requested lengths, all roots of their respective factors. Degree and monicity exhaust the root sets. The subgroup `rootAction` consists of simultaneous permutations realized by a single automorphism and is required to equal the whole product. Thus this condition rules out common subextensions that would still permit surjectivity on each factor separately. For Theorem 2, `goodPatternCount` excludes every bad coprime factorization of the specified degrees, which is sufficient for the stated proportion. For Theorem 8 there is just one factor.

| Degree | Lean declarations | Exponent or conclusion |
|---|---|---|
| 3 | `theorem_eight_cubic` | O(T^(6+ε)). |
| 4 | `theorem_eight_quartic` | Two-sided order T¹³. At most O(T^(12+ε)) irreducible exceptions fail the even-dihedral condition. |
| ≥ 5 | `theorem_eight_higher` | O(T^(D−1/2+ε)). |

`QuarticSemantic` uses the substitution X ↦ X + tr(A)/4 over ℚ and tests invariance under X ↦ −X. It requires a group isomorphism between the actual splitting-field Galois group and `DihedralGroup 4`, as well as order eight. The exceptional set is a filter of the original rational matrix family. This avoids inferring the assertion merely from a count of the internal parametrization.

For n ≥ 5, `weightedIntegral` bounds every coefficient of index k by (2n)ⁿT^(n−k) and requires an integral monic polynomial of degree n. `ExceptionalPrimitiveBound` treats the primitive branch and `ExceptionalBound` treats its full complement. The selected trace-zero exponent is n(n−1)/2 − 1/2 + ε. Returning to all traces gives n(n−1)/2 + 1/2 + ε. In `ExceptionalTransfer` the polynomial bound and the multiplicity bound each use ε/2. Their exponents add to n²−n+1/2+ε, exactly D−1/2+ε. The halves are in ℝ. The final asymptotic uses ε=1/2, a valid positive choice. The hypothesis on the body is only `b : Body`, as the transfer bounds its multiplicities by those for the entry box.

The [companion paper](https://github.com/LucaBlanchi/lucablanchi.it/blob/f37b0385521029e15fbc8e8356efa709004d95bc/src/content/ai-math/prescribed-characteristic-polynomial.typ) supplies the uniform estimate of its Theorem 1. In `Matrices/PrescribedResults.lean`, the orbital estimate gives `type_bound`, from which `Matrices.Prescribed.uniform_bound` follows by summing over types. In `Matrices/UpdatedResults.lean` we apply it for n = 3, n = 4 and n ≥ 5 to bound the number of matrices per exceptional characteristic polynomial. Summing over the exceptional polynomials gives the matrix bounds of §§8–9. The final statements require no prescribed-polynomial estimate as a hypothesis.

## Proof choices

In §§1–7 rational graphs give the lower bound for flags. The heights argument uses reduced bases of projected lattices. The formal proof of the plane count uses binary reduction, Möbius inversion and angular integration. Direct estimates of cell radii and comparisons of harmonic sums at different cutoffs suffice for the incidence estimates. The auxiliary bounds for an arbitrary height interval and for ratios of successive minima in §5 are not separately asserted in their printed form. For lines, summation by parts uses a homogeneous weight of degree one, preserving the coefficient and the O(1) remainder in the harmonic sum.

The primitive-case proof supplies an explicit progression bound in `sieve_square_count_explicit` in `SieveHalfSquareCount`, using a Stepanov argument and an additive sieve. It does not import the general Weil bound. `exceptional_regular_bound` in `ExceptionalRegular` supplies an elementary uniform bound for nonsingular isolated solutions, sufficient in place of general Bézout. The quartic curve bound is specialized to the cubic equation with the required weighted coordinate bounds in `curve_count` in `QuarticCurveCount`. The alternating-matrix argument proves the needed estimates in dimension six directly, including `singularAlternating_isTheta` in `AlternatingLower`. The exponents in the formal statements agree with the manuscript.

The formal proofs cover the stated results. They do not establish every background theorem cited in either manuscript. The package’s `FullAudit.lean` checks the axiom dependencies of the principal declarations.
