# Statement map

All targets belong to the namespace BoundaryMinors in module Solution.
Numbering follows the 14-page [snapshot](paper/main.tex).

| Manuscript | Target | Scope |
|---|---|---|
| Section 4, incidence minors | `unit_bound` | Matrices with at most one positive and one negative unit per row have determinant of absolute value at most one. |
| Proposition 4.1, order | `torsion_order` | Integral cap detection bounds the torsion order by P raised to the full support size. |
| Proposition 4.1, joint estimate | `torsion_support` | Rational detection adds the Betti sum of the same parity from the chosen degree through the cycle dimension to the logarithm of the torsion order. |
| Lemma 5.1 | `cap_length` | The sum of lengths of the cap images in one parity is bounded by the sum of lengths of the coefficient ideals. |
| Proposition 5.2, Smith factors | `spectral_mass` | A diagonal presentation by integral matrices exists for every rectangular p-adic matrix. Its sum of norms is unique. |
| Proposition 5.2 | `spectral_lower` | The sum of the spectral masses of the cup matrices is bounded by the relative rational p-adic volume for every finite family in degrees of one parity. |
| Proposition 5.2, determinant form | `determinant_lower` | The geometric mean lower bound for square nonsingular blocks of positive total size. |
| Theorem 5.3, torsion profile | `torsion_profile` | The finite-precision inequality at every layer follows from the listed split integral cohomology summands and cap injectivity. |
| Theorem 5.3, coefficients | `coefficient_exponents` | Nonzero p-adic coefficients have integral norm exponents and the required maximum exists. |
| Theorem 5.3 | `denominator_bounds` | All three inequalities for each relative representative, with explicit top homology, cap duality and cohomology hypotheses. |
| After Theorem 5.3 | `volume_interval` | The rational p-adic class volume lies between the stated minimum and the integral p-adic class volume. |
| Corollary 5.4, split summands | `deep_torsion` | Each parity gives a lower bound from deep torsion even when only some summands are specified. |
| Corollary 5.4, universal coefficients | `residual_betti` | Complete integral data give the exact mod-p Betti number in every degree up to the top. |
| Corollary 5.4 | `residual_volume` | The maximum of the two residual Betti sums equals the maximum free sum plus the total number of p-primary factors. It bounds rational p-adic volume from below when each factor is deep enough. |
| Proposition 6.1, determinant bound | `minor_bound` | For a compressed minor of positive order r the bound is P^r−J^r. Odd dimension uses J=0 and permits deletion of faces. Even dimension uses J=P−1 and retains all faces by grouping. |
| Proposition 6.1 and subsequent gap, algebraic lifting | `lift_mod_prime` | An integer combination of simplices with every boundary coefficient divisible by p^k lifts modulo p to an exact integer cycle if p^k exceeds the threshold. Faces may form an infinite set. |
| Proposition 6.1, alternating boundary | `alternating_structure` | Arbitrary face maps with n+1 alternating incidences satisfy the algebraic assumptions. No nondegeneracy or distinctness constraint is imposed. |
| Proposition 6.1, both thresholds | `singular_thresholds` | For degree-one singular cycles and dimension at least two the rational minimum bounds all three quantities below for p greater than D(V−1). For p greater than D(N) both p-adic minima are attained at N, at least V. |
| Paragraph following Proposition 6.1 | `singular_gap` | For any k with p^(k+1)>D(N), the mod-p size lifts to p-adic integers or every p-adic integral cycle costs at least N+p^(−k). The latter lower bound also holds over the field if it does not exceed p. |
| Proposition 6.1, fundamental classes | `class_thresholds` | Both comparisons for homology classes given only the integral generator, with attainment at the second threshold. |
| After Proposition 6.1, fundamental classes | `class_gap` | A representative on N simplices or the precision gap for the infima over the specified classes. |
| Section 6, change of coefficients | `top_generators` | Generation in all four coefficient systems if integral homology one degree lower has no p-torsion. |
| Introduction, exceptional primes | `nonzero_degree` | An integral multiple of nonzero degree realizes the rational minimal support. |
| Introduction, exceptional primes | `large_prime_agreement` | Above the first threshold, any prime avoiding that degree gives equality of the four volumes. |
| Introduction, exceptional primes | `eventual_agreement` | All four volumes agree for every sufficiently large prime. |
| Section 7, universal lower estimates | `parity_floor` | Degree one forces one simplex in odd dimension and two in even dimension. Integral p-adic volume dominates the mod-p minimum. |
| Appendix, cost three | `two_term_volume` | The obstruction modulo p² and a two-term integral cycle imply field volume p+1. This includes p=2. |
| Section 7 and Appendix, Theorem 2 | `prescribed_volumes` | Simultaneous volume formulas and inequalities from integral cycles, cohomology and the single-simplex obstruction. Construction of manifolds with these data remains external. |
| Section 3, Theorem 1 | `stable_vanishing` | A fixed nonzero degree and uniformly bounded mass give both rational vanishing results and the other two away from its primes. |
| Section 3, Theorem 1 | `stable_lower` | Linear rank growth and cap injectivity bound stable mod-p and integral p-adic volumes below. |
| Proposition 3.2 | `product_growth` | Product ranks and cycles of omitted degrees imply both bounds uniformly in the degree tuple. |
| Section 3, Theorem 1 | `stable_product` | Under transfer to product covers, stable integral volume is positive exactly when some prime divides all indices. |
| Proposition 3.2 and Theorem 1 | `assembled_products` | Product bounds from fixed-degree maps, lifts and rank growth on the factors, with cap detection on the product. Cofinality of product covers gives the stable criterion. |
| Section 3, Theorem 1 | `stable_sources` | Both vanishing and the stable lower bounds for one tower from maps of fixed degree and homology ranks. |
| Section 3, transfer | `cover_transfer` | A finite topological covering of the prescribed degree transfers integral fundamental cycles with controlled mass and exact chain projection. |

## Section 3

A `Family` records the simplicial sets of a family of covers, integral
top generators and positive degrees. Stable costs are infima over
this index type, with each cost divided by its own degree. The single
tower upper bound uses unbounded degrees and representatives of a
fixed nonzero multiple of the fundamental class with bounded cost.
The lower bound uses mod-p cap injectivity and one mod-p Betti number
growing at least linearly with the covering degree.

In `stable_sources` the bounded representatives are constructed by
pushing forward a single integral cycle under a family of maps of
fixed degree. The rank input is on homology.

For `product_growth` and `stable_product`, the product cover `P d`
has covering degrees d(i)+1. The hypotheses give a mod-p rank and cap
injection in the product and a multiple of the integral top class for
each prime. The degree of the multiple is the product of the omitted
spherical indices. Its mass is bounded uniformly by a constant times
the product of the retained covering degrees. `Transfer` is the existence,
over each member, of a product cover for which lifting cycles costs at
most the relative degree times the original mass.

The stronger `assembled_products` constructs these multiples and derives
the product ranks. A leaf of `Assembly` supplies the integral generator,
a covering of a fixed base, maps from a fixed source realizing the
index, and for primes dividing the index a homology rank at least d(i)+1
in some degree up to the factor dimension. Nodes take Cartesian products
of simplicial sets and chain cross products. The assembled product is
identified with the given one by an isomorphism carrying the product
cycle to the chosen class. Mod-p cap detection there is an input.
For stable volume the degree must be the product of the factor degrees
and every cover must admit a product refinement.

Coverings here use `Sheets`, which records a projection of the specified
degree on top homology and lifts of simplices compatible with faces up
to permutations of the sheets. For singular simplicial sets,
`External.topological_sheets` derives these data from a topological
covering with the specified fiber cardinality and homological degree.
The target `cover_transfer` applies this result to any representative.
The construction of connected sums and the classification of covering
spaces needed for cofinality are external.

## Section 4

For each degree from 1 through the dimension m of the cycle, integral
cap injectivity suffices for the torsion-order estimate, and injectivity
also over the rationals yields the stronger logarithmic estimate.
The Betti sum stops at m. Vanishing above the manifold dimension is
external. Both statements allow relative cycles on simplicial pairs
and use the full support of the given integral representative.

## Section 5

The results hold for every simplicial set and subcomplex. In particular
one can use the singular simplicial sets of a space and a subspace.
The chain groups use finite support and keep degeneracies. Relative
homology is the submodule of classes of cycles in chains modulo the
subcomplex and the boundaries. The mass omits simplices in the
subcomplex. Integral p-adic cochains are represented in the p-adic
field with all values in the closed unit ball. Relative test cochains
also vanish on the subcomplex.

The diagonal presentation of a rectangular matrix D uses integral
matrices U, V, W and T with U D V = diag(z) and W diag(z) T = D.
This permits extra zero entries. Any ordinary Smith presentation after
clearing denominators gives such data by discarding zero rows and
columns and undoing the scaling. The sum of the norms is unchanged by
any two-way integral presentation, and its existence is proved in Lean.

For Theorem 5.3 `Oriented` supplies an integral p-adic top cycle z,
generation of top homology by z, nonvanishing after inclusion into the
field and cap injectivity in each degree at every positive precision.
`Reading` specifies split integral summands in each degree, namely
free abelian groups of ranks B(d) and cyclic groups with orders p^t.
For a complete decomposition the free ranks give the rational Betti
numbers in the finite CW setting. Their identification by a topological
comparison theorem is external. The bounds hold separately in **each**
parity. The formal list in parity ε joins the cyclic summands of d
and d+1 for d in the parity. Hence every intermediate degree occurs
once. Representatives for the three estimates have no terms in the
subcomplex. The volume statements drop this restriction by filtering.

For the exact residual comparison `Complete` requires all recorded
exponents to be positive and multiplication by p to be invertible
on the omitted summand. The comparison assumes the standard absence
of p-primary factors in degrees zero and m+1. The proof derives the
coefficient change and parity sums. These are statements on general
pairs satisfying the displayed hypotheses. Neither a triangulation nor
Poincaré–Lefschetz duality is derived from manifold charts.

## Section 6

The formal dimension is n+1, the domain of a simplex has n+2 vertices.
Each chain uses an arbitrary small finite index type with one continuous
map and one coefficient per index. Duplicates and zero coefficients are
allowed. Combining repeated terms does not increase mass or support.
Least requests existence at the stated size and minimality for all such
families. Lower quantifies over each cycle individually, avoiding any choice
of convention about the infimum of an empty set. Optimum adds attainment.

The preceding finite-family formulation allows arbitrary integer
orientation tests. The class formulation uses `Generator z`, saying
that the integral homology in the specified degree is infinite cyclic
with generator [z]. It computes genuine volumes of the images of [z]
under coefficient change. The support infimum is taken in ℕ and the
two norm infima in ℝ. Existence of representatives, the minimum for
support and attainment in both p-adic comparisons above D(N) are proved.
`top_generators` also proves generation modulo p if the adjacent
integral homology has no p-torsion. None of the class comparisons needs
this additional hypothesis. The manifold orientation theorem providing
the integral generator is external.

## Section 7 and Appendix

`prescribed_volumes` takes the integral top generator and the following
data. `Away` gives one nonzero-degree cycle on at most the parity floor
number of simplices with no prime divisors outside S in its degree.
`LocalData` gives cap injectivity at each finite precision, split
integral cohomology through the next degree with enough summands
visible at depth k, and a small integral cycle with degree of valuation k.
For the three exceptional small odd dimensions at p=2 and k=1,
the cycle has coefficients 1 and 2, and the additional `NoSingle`
condition excludes a single simplex with unit coefficient representing
twice the chosen class modulo four. The proof derives all four volume
comparisons simultaneously. These are conditional statements on a
given simplicial set. They do not construct the required manifolds
or prove that the Moore-space models satisfy the hypotheses.

The other results of the manuscript, including the geometric realization
of sets of exceptional primes and the auxiliary computations in the
appendix, are outside this project. The snapshot contains the manuscript
alone. Its ancillary Python code is not an input to the formalized proof.
