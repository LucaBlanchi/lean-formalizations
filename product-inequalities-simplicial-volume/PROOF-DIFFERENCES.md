# Comparison with the manuscript

## Local estimates

The proof avoids the Hodge star and exterior algebra. Write S for the first
block of p+1 slots, r for the common vertex, and T for the right block of q+1
slots. Let f and g denote the two evaluations as functions on vertex
permutations. Multiplying g by the sign gives a function invariant under
swaps inside T. Therefore one may replace f in the pairing by the mean of
its translates swapping r with each member of T. Call this mean F. The
cocycle identity and antisymmetry give

    E F² = (p+q+1)/((p+1)(q+1)) E f².

The modules Pivot, Parity and Euclidean use finite sums before division.
For an odd number of zero-sum entries in the unit interval [-1,1],
the positive and negative parts have equal mass, each bounded by the
smaller of their two cardinalities. This gives the extra parity saving
without a convexity argument.

For p=2 the signed row sums of the tournament determine the relevant
pair correlation. Rows, Tournament and Triangles use an exact second-moment
identity and the minimum square allowed by parity. Round through Sharp
prove sharpness via two almost-balanced cyclic tournaments. Averaging the
two handles opposite vertices when the number of vertices is even.

## From simplices to homology

The proof uses real finite chains with the sum of absolute coefficients
and the algebraic quotient by boundaries, without closure. The formalized
Hahn–Banach argument attains the dual value in the seminormed quotient.
The standard simplex is Mathlib's topological real StdSimplex. It is
parametrized by the number of vertices. Chain maps and cochains are
written in this singular model rather than via a categorical comparison.

The chain homotopy uses the first vertex in the universal simplex as cone
point. It needs no norm bound because its only role is equality of evaluations
on cycles. Alternation itself is norm nonincreasing. Signed lattice paths
give the staircase shuffle, its boundary identity, and its pairing with
Alexander–Whitney. The latter reduces to the unique path taking all horizontal
steps first. The cycle-level bound is transferred to homology by showing
that changing either representative by a boundary changes the shuffle by a
boundary.

In degree one, an alternating bounded cocycle has a potential. Its value
at x is the supremum of evaluations over edges ending at x. Filling two
successive edges by an explicit continuous triangle and reversing the
second edge gives the coboundary formula. This replaces the argument by
self-covers of loops.

## The cup square

For Proposition 4.1 there is an elementary alternative to the convex
polytope argument. For a closed alternating cochain f on five vertices put
x(i,j) = f(o,i,j) and let a,b,c,d,e,g denote its entries 12,13,14,23,24,34.
The alternating product on this simplex is one third of Q = ag − be + cd.
Indeed, right multiplication of the averaging permutation by each of two
transpositions yields the other two pairings. Their signed sum is constant
since Q is alternating also in the pivot o, by closedness.

After a sign change and cyclic rotation of 2,3,4 we may assume that a,c ≥ 0
and b ≤ min(a,c). We need only an upper bound since exchanging two vertices
negates Q. When b ≥ 0,

    Q = b(d+g−e) + (a−b)g + (c−b)d
      ≤ a + (c−b)(1+b−a) ≤ 1 + b(1−b).

When b ≤ 0, apply g ≤ 1, d ≤ 1+b−a and e ≤ min(1,1+c−a). They give

    Q ≤ 1 − (1−a)(1−c) − b min(1−a,1−c)
      ≤ 1 + t(1−t),    t = min(1−a,1−c).

Both bounds are at most 5/4. The example uses (1,1/2,1,1/2,1/2,1).
Lean checks its cocycle condition and all triangle bounds. For passage to
cohomology the proof checks the bounded primitive for alternation, the cup
differential, invariance under changing representative, and passage to the
infimum, including zero-seminorm classes.

## Several factors of degree two

The proof of Proposition 4.2 bypasses Banach's symmetric multilinear theorem
and skew normal form. It proves an operator bound on arbitrary alternating
arrays instead. No assertion of priority is made for this bound.

On V of size N = 2k+1, the inner product in degree n is the sum of pointwise
products over all ordered n-tuples divided by n!. Write Eᵢ for exterior
multiplication by the ith coordinate and Iᵢ for contraction. The proof uses
signed deletion and insertion, checks adjointness, and verifies the
anticommutation relation directly. Use E(v), I(v) for linear combinations
and s for the all-ones vector. An array in positive degree is horizontal
when I(s) kills it.

For a centered skew matrix A with rows Aᵢ, define

    L = (1/2) ∑ Eᵢ E(Aᵢ),     C = (1/2) ∑ I(Aᵢ) Iᵢ,     e = (1/2) ∑ Aᵢⱼ².

Then C is adjoint to L. For horizontal F of degree 2r and r ≥ 1 we have

    ‖LF‖² = e ‖F‖² − ∑ ‖I(Aᵢ)F‖² + ‖CF‖².

For G = CF, put PᵢG = EᵢG − E(s)G/N. Then

    ∑ ⟨PᵢG, I(Aᵢ)F⟩ = −2 ‖G‖²,     ∑ ‖PᵢG‖² = 2(k−r) ‖G‖².

Expand the sum of squares of I(Aᵢ)F + PᵢG/(k−r). When r < k this bounds
the loss term below by 2‖CF‖²/(k−r). Adjointness and induction now give

    ‖LF‖² ≤ (r+1)(k−r)/k · e ‖F‖²

for every horizontal F of degree 2r, with equality in the initial scalar
step. The Lean proof is in Fock through FockYang.

A degree-two cocycle on the simplex gives an alternating three-slot
array D killed by E(s). Hence A = I(s)D/N satisfies E(s)A = D and
e = ‖D‖²/N ≤ k(2k−1)/3 for a normalized input. For an alternating
cocycle G with 2r+1 slots, its cup product with D on the left, after
alternation, is 2LG/((2r+1)(2r+2)). The identity follows by inserting a
vertex into G, summing over the possible replaced slots and permuting the
vertices. Since I(s) commutes with L and scales norms of cocycles by √N,
the preceding operator bound applies to I(s)G. The constants telescope.
See FockPairs through FockBound.

Finally FockDescent and FockProducts compare all alternated products
with ordinary iterated Alexander–Whitney products modulo bounded
coboundaries, and take infima by continuous approximation. FockPull,
FockCross and FockSeries evaluate the resulting cochains on products of
arbitrary two-cycles using norming cocycles, without any manifold hypothesis.

## Theorem 1.2

In all three cases we work with a norming cocycle on the product.
Alternate both cycles and the test cocycle. Each individual face of
each alternated cycle vanishes. In particular, all first-factor simplices
can be matched along their zeroth faces without clearing denominators.

For coefficients xᵢ in one fibre of that face map, use the transport

    Pᵢⱼ = (xᵢ |xⱼ| − |xᵢ| xⱼ) / ∑ₖ |xₖ|.

Its row sums are xᵢ, its column sums are −xⱼ and its absolute mass is
∑ᵢ |xᵢ|. The matching simplices extend to a simplex with an extra apex.
Fold the two apex weights u,v to |u−v|, adding 2 min(u,v) to the weight
of a common vertex. At u=v both maps agree. Antisymmetrization of
this lift between the two apices preserves the marginal and the norm.
See Matching, Folding and Gluing.

Evaluate the cocycle on these lifted simplices and the alternated
second cycle. The resulting array on lists of grid vertices is alternating
in slots and columns, skew in the apices, and zero when a column is
missing. Its restriction to one half is the unpaired evaluation. All
the identities, including closedness, follow in Sample and Realize.
The ambient norm bound T is the product of the original chain norms.

### First degrees two and three

Reserve row 2 as an anchor. Prepending one vertex at the anchor in a
fresh column preserves the hypotheses used in the finite calculation.
The deletion of that vertex gives zero, so closedness persists. The
staircase recursion bounds the discarded terms by Pascal's identity.
Thus a fixed saving at the starting degree persists in every larger
second degree. See Tables, Growth and Upper.

Saving and TwoSaving prove the estimate 9T/2 for six signed paths.
ThreeSaving proves 19T for twenty paths. All row, column and slot
permutations used in these identities are given explicitly. The finite
calculations were found by linear programming. Neither solver output
nor any floating-point bound is assumed by a Lean proof.

### First degree four

Fix a grid and a consistent rule selecting a vertex of every nonempty
subrectangle. Cone the alternating sum of the recursively constructed
facets to that vertex. The product boundary squares to zero. The resulting
assignment and the signed staircase assignment are chain homotopic through
a homotopy carried by the subrectangles. The two assignments therefore
agree against every relative cocycle. See Rectangle through Pulling.

On an alternating test cochain the repeated cone points contribute
zero. Only the two facets missing the chosen vertex can contribute.
Induction gives the binomial bound. If a desired simplex is obtained
by successively attaching leaves to a bipartite tree, give its first leaf
priority and continue recursively after deleting its row or column.
The simplex then contributes once with prescribed sign, at a remaining
cost of at most the binomial coefficient minus one. See Count and Trace.

EqLift symmetrizes the lift over base rows. Pyramid and MakePyramid
retain a common signed lower estimate D for every such half-simplex.
Attaching extra columns as leaves and averaging over the base rows
preserves the hypotheses, including D. FourBase, FourRename,
FourRelations and FourSaving encode the sixteen trees from the paper's
trees45.json by their oriented peeling orders. The two apex deletions
supply 2D per relation. The total tree weight is 24, and after the
explicit permutations and cancellations the remaining terms cost at
most 47T. Thus 48D ≤ 47T and the saving is 1/48. This verifies the
needed inequality directly, without invoking the determinant argument
or geometric triangulation results in the paper.

## Real cycles and lists with paired faces

The final reduction of Theorem 1.1 in §3 uses density of rational cycles.
`Proofs/Paired` instead decomposes a finite real cycle exactly. Choose
a rational basis of the reals and approximate its inclusion by rational
values so that the resulting additive map is positive on the finitely
many absolute coefficients. Clearing denominators on these coefficients
gives natural multiplicities. Additivity preserves all face equations.
Subtract the largest possible multiple of these integral weights and
recurse on the strictly smaller support. The signs stay fixed throughout,
so the weighted lengths add up to the original norm. Every integral list
has the same number of positive and negative occurrences of each face,
giving the required bijections.

The product estimate now transfers by linearity in each argument and
passage to quotient seminorms. In degree (2,2) the reverse implication
uses the triangle inequality and the forward implication also uses the
proved lower bound. Splitting vertices into surface components, identifying
their fundamental classes and applying the sharp surface product theorem
remain geometric steps outside this formalization.
