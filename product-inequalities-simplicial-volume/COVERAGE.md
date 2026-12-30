# Coverage

The statement numbers refer to the nine-page paper reproduced from
[paper/main.tex](paper/main.tex). All targets live in namespace
`ProductVolume`, module `Solution`. The reduction to paired simplices is an equivalence. Its geometric side
is still needed to obtain the unconditional sharp upper bound in degree (2,2).

| Paper | Target | Scope |
|---|---|---|
| Lemma 2.1 and (2.1), local estimate | `euclidean_bound` | On a finite simplex, the square of the averaged cup is bounded by the number of vertices divided by the product of the parity-adjusted weights. Both input cochains are normalized. |
| Theorem 1.1, local constants | `simplex_bound` | For p,q at least two the alternating product has absolute value at most 2/3 in bidegree (2,2) and 3/5 otherwise. |
| Proposition 3.1, upper bound | `tournament_bound` | If the first degree is two, m equals q plus q mod 2. The normalized bound is (m+2)/(2(m+1)). |
| Proposition 3.1, sharpness | `tournament_attainment` | For every finite numbered simplex and admissible choice of slots there exist alternating real cocycles attaining the local constant. |
| Proposition 4.1 | `square_bound` | On every simplex family, the cochain square preserves boundedness, closedness and equivalence modulo bounded coboundaries. The infimum of bounds on representatives of the square is at most 5/12 times the square of the infimum. See Singular.cup_square for the equivalent quotient statement. |
| Proposition 4.1, local sharpness | `square_local`, `square_example` | The normalized alternated square has absolute value at most 5/12 everywhere, attained by a cocycle on the ordered 4-simplex. |
| Proposition 4.2 | `many_cups` | Arbitrary first k bounded degree-two cocycles. Their iterated Alexander–Whitney product descends to bounded cohomology and obeys the bound with coefficient Cₖ. `squareConstant` is Cₖ², with the odd double factorial expressed as the product of successive odd integers. See Singular.family_cost for the quotient statement. |
| Consequence of Proposition 4.2 | `many_products` | At every positive length, iterated signed shuffles of two-cycles are cycles of seminorm at least the product of the individual seminorms divided by Cₖ. The inductive predicate records the original cycles and their seminorm product. See Singular.Series.lower for the statement on classes. |
| Theorem 1.1, bounded cochain estimate | `cup_bound` | For arbitrary simplex families the alternating Alexander–Whitney product of alternated normalized cocycles satisfies the two uniform bounds on every simplex. |
| Proof of Theorem 1.1, pairing | `cross_pairing` | Pairing Alexander–Whitney with the signed staircase product gives the product of pairings whenever the first cochain is alternated. |
| Proof of Theorem 1.1, degree one | `one_vanishes` | Every real singular one-cycle in any space has zero quotient seminorm. |
| Theorem 1.1, shuffle construction | `shuffle_closed` | The explicit signed shuffle product carries cycles of positive total degree to a cycle in the product space. |
| Theorem 1.1, lower bounds on cycles | `lower_cycles` | For all positive bidegrees the quotient seminorm of the explicit product cycle satisfies the asserted lower bound. |
| Theorem 1.1, lower bounds on classes | `lower_homology` | A single class represents the shuffle on every pair of representatives and satisfies the lower bound with coefficient 3/2 or 5/3. |
| Section 5, gluing step of Lemma 5.1 | `gluing` | Exact equal-norm skew lift on real singular chains, with vanishing of one specified face. This replaces integral pairing and cutting, and is not the full abstract transfer lemma for arbitrary relative triangulations. |
| Theorem 1.2 | `upper_homology` | All stated bidegrees, arbitrary topological spaces and real singular homology classes. The savings are strengthened from 1 to 3/2 for first degree 2 and from 1/2 to 1 for first degree 3. The saving 1/48 for first degree 4 is unchanged. |
| Theorem 1.1, reduction | `Singular.Paired.cycle_of_pairing` | A signed simplex list with bijections between opposite occurrences of each face has zero boundary. |
| Theorem 1.1, reduction | `Singular.Paired.exact_decomposition` | Every finite real cycle is an exact positive combination of such lists with total weighted length equal to its mass. |
| Theorem 1.1, reduction | `Singular.Paired.test_criterion` | For p+q positive, any nonnegative upper coefficient holds on all real classes if and only if it holds on paired lists with cost given by their lengths. |
| Theorem 1.1, reduction | `Singular.Paired.surface_reduction` | Equality for all pairs of real two-classes is equivalent to the upper bound 3/2 on paired triangle lists. |

The homological product is characterized on all cycle representatives.
Each class has such a representative by the image definition of homology.
Consequently the existential conclusion uniquely determines the class.
Degrees are natural numbers. The use of a space in each argument allows
unrelated universes.

The local formulation uses all permutations of the vertices. A face cochain
is insensitive to permutations of the unused slots, changes sign on swaps of
used slots, and satisfies the replacement form of the cocycle identity. The
lemma `Singular.eval_face` proves that every alternating singular cocycle with
the specified bound yields precisely the required input. In the converse
sharpness example, the entries for any face are determined by its ordered
vertices alone.

Excluded are the upper bound establishing equality for all degree-two classes,
the general relative-cycle form of Lemma 5.1, the auxiliary geometric and combinatorial statements of Sections 5 and 6, the integral and relative examples in Sections 7 and 8, and the geometric
identification of the homological product of fundamental classes. The only
degree-zero convention is the augmented chain boundary. The class theorem
requires both degrees positive, where the convention has no effect.
