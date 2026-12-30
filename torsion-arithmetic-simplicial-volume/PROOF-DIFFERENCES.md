# Alternative determinant and lifting arguments

The boundary matrix has simplices as rows. This transpose convention
keeps the row expansion and Lean's alternating determinant in the same
order. A color on each face groups coordinates with that color. In odd
dimension a face can also be dropped.

## Determinant

Write each row as a sum of P elementary rows. Match negative incidences
arbitrarily to distinct positive ones before collecting repeated faces.
In even dimension this leaves exactly one positive incidence. After
grouping faces each elementary row still has at most one positive and
one negative unit. Every determinant in the multilinear expansion has
absolute value at most one. Indeed, if all row sums vanish so does the
determinant, and otherwise expansion in a row of nonzero sum removes a
single unit. In even dimension the (P−1)^r terms for which every row chose
a matched pair have zero row sums. This gives the improved bound directly.

## Lifting

Choose a nonsingular grouped minor A of maximal order r. Its grouping
detects the full kernel. To see this, suppose a vector in the grouped
kernel has nonzero original boundary at a face t. Give t its own color.
Adding that new column to the old color of t, when it had one, restores
the old columns without changing the new determinant. Use the vector
as the first row combination, followed by the r chosen rows. Expansion
in the first row now gives its boundary at t times det A. By linearity
one original row would already give a nonsingular grouped minor of order
r+1. This contradicts maximality.

If the original boundary of x is divisible by q=p^k, use the adjugate on
the r chosen rows to correct det(A)·x by a vector divisible by q. The
result lies in the grouped kernel, hence in the full kernel. Since
0<|det A|<q, cancel common powers of p and invert the residual scalar
modulo p by Bézout. The proof includes the empty-support and rank-zero
cases, and restricts an arbitrary face set to the finitely many faces
that actually occur.

## Volume comparisons

Reduction of an integral p-adic cycle retains all unit terms. A
nonintegral p-adic term by itself costs at least p. The algebraic lifting
argument gives a cycle whose evaluation is one modulo p. Scaling by the
inverse evaluation in the rationals and p-adic integers gives both
degree-one cycles. For the gap, a cycle cheaper than N+p^(−k) has N unit
terms and all other terms reduce to zero modulo p^(k+1). The same
argument lifts these N terms. Choosing k equal to the floor of the
base-p logarithm in the manuscript gives its stated result.

## Spectral lower bounds

The modules in Proofs/Geo from Definitions through Length adapt the
proof of the cap filtration in the same repository’s
cap-products-simplicial-volume project. There are no imports from that
project. For Proposition 5.2 the argument uses a different property of
the same filtration. For a test cocycle of degree d and a relative
cocycle of complementary degree m−e, with d < e and d and e of the
same parity, the mixed evaluation vanishes. The entire pairing table
therefore becomes block triangular.

* Spectral through Smith construct a diagonal presentation by pivoting
  on a largest entry in p-adic norm. The quotients needed for row and
  column operations are integral. Both directions of the transformation
  are stored.
* Schur and Triangular consider a matrix F diag(c) G with F and G
  integral. For each positive real t, the determinant of any square
  restriction of size n has norm at most
  tⁿ ∏ max(1, ‖cⱼ‖/t). This follows by adding an identity block and
  bounding each permutation term with row and column weights.
* Apply the estimate to the diagonalized blocks restricted to entries
  of norm greater than t. Taking logarithms gives an inequality for
  the sums of positive parts of log(‖x‖/t). Tangents and MassOrder
  recover a bound on the sum of norms using a finite piecewise linear
  minorant of the exponential. This also proves uniqueness of the sum
  for the two-way integral presentations.
* DetNorm and DetBound prove the determinant corollary by the tangent
  inequality for the logarithm at the common geometric mean.

## Torsion and denominators

Lift through Summands construct independent residues by hand. A class
in degree d has two sources of variation, integral classes modulo p^k
and integral classes killed by p^k in degree d+1. For the latter, choose
a primitive of p^k times the cocycle. Lifting a relation to integral
cochains and applying the coboundary distinguishes the second choice.
It then distinguishes the first. Complete through Dimension prove
surjectivity at precision one by reversing the construction.

ReadWord through LayerBound combine the digits in all degrees of one
parity. A coincidence of the combined evaluations on the support would
force the classes to agree in the largest differing degree by capping
and projecting to the back faces. Counting possible residues yields the
torsion profile after clearing the denominator. This proof does not
assume a chosen splitting over a finite coefficient ring.

Weights through Maximum evaluate the weighted inequality using a finite
recursion. Once a layer function is affine, the tail depends only on
its value and slope, and the slopes are ordered by the profile itself.
Double verifies the extra maximal coefficient for an absolute cycle in
positive even dimension by testing the boundary on the constant one.

## The joint support estimate

The proof of Proposition 4.1 selects a nonsingular grouped minor of
the front coboundary matrix and embeds the torsion classes into its
finite lattice quotient. It proves injectivity by clearing torsion and
using maximality of the minor to recover all rows from the chosen ones.
The quotient cardinality follows from integral lattice index. Over the
rationals the chosen pivot columns yield independent vectors in the
kernel of back-face evaluation at the first degree. Subsequent degrees
of the same parity use the filtration from the cap-length proof.

## From degree tests to homology

The integral boundary operator has a projection onto its kernel, by
eliminating leading indices in a well-order of the faces. Composing
with the integral homology coordinate constructs the degree test.
For the three characteristic-zero rings in the comparison, take a
basis of the free abelian subgroup generated by the finitely many
coefficients. The coordinate cycles are integral, so generation in
integral homology implies generation over the new ring.

A mod-p fundamental cycle evaluates to one on the reduced test.
For the converse, extra mod-p classes can occur in general simplicial
sets. The proof sidesteps that issue. Every integral p-adic fundamental
cycle reduces into the specified class. When a small mod-p cycle lifts,
its degree after lifting is a unit. Normalizing the lift gives the
required class by characteristic-zero generation. This argument also
handles the gap. It avoids any universal coefficient hypothesis in
the thresholds. Finally the coordinate argument on an optimal rational
support gives an integral cycle of nonzero degree. Its prime divisors
and the primes below or at the first threshold contain every exception.

## Prescription

At an exceptional prime, the denominator exponent either reaches k,
forcing at least the parity floor times p^k, or falls below k. In the
latter case the first torsion bound counts all factors of exponent at
least k. This yields the required lower bound without any assumption
about unrecorded summands. Normalizing the small integral multiple
gives the reverse inequality.

The special calculation works at a general prime. If a cycle of cost
less than p+1 is nonintegral, precisely one term has norm p. Multiplying
by p and reducing modulo p² leaves one term with unit coefficient.
When this representation of p times the chosen class is impossible,
a two-term cycle with coefficients 1 and p in degree of valuation one
gives equality at cost p+1.

## Cyclic cover estimates

The proof takes the ideal generated by the omitted degrees over
*all* primes. Its generator has no prime divisor because each prime
misses its corresponding degree. Membership of one in this ideal
gives a single finitely supported integral combination independent
of the cover. The maximum over primes exists because retained sets
belong to a finite power set. When no prime is common to all factors,
every retained product on the diagonal is at most the total degree
divided by the common covering degree. This forces the infimum to
vanish. The reverse bound descends through the transfer condition.

## Products and transfer

The product proof builds an integral chain map by acyclic models.
For two standard simplices, the product has a least vertex. Coning
the prescribed boundary from that vertex specifies the universal
chain recursively. Pushing this model forward gives the product on
generators. The mass of the universal chain gives a constant for
each pair of dimensions.

The lower bound needs independence of certain products in homology.
A family of independent homology classes over the field admits dual
cocycles by linear extension. Successive subtraction of coboundaries
normalizes them to vanish on degenerate simplices. On the universal
chain, evaluation by a normalized exterior product detects only terms
whose front and back projections are identities. Indeed, any other
order-preserving self-map of a finite ordinal has a repeated value.
The total coefficient of the surviving terms is one. Thus dual
families multiply, and induction gives the desired rank estimate
without requiring a decomposition of all the product homology.

For transfer, evaluation at any point of a standard simplex identifies
the set of lifts with the fiber over that point. This uses contractibility
and local path connectedness of the simplex. Restriction to a face is
injective on lifts by uniqueness, hence bijective by the common finite
cardinality. Summing all lifts therefore commutes with the boundary.
Projection gives precisely k copies of the input chain. The specified
degree k of the projection on integral homology and cancellation of k
prove that transfer carries the chosen generator to the chosen generator.
The covering arguments adapt local proofs from the repository’s
simplicial-volumes-projective-lens-spaces project.
