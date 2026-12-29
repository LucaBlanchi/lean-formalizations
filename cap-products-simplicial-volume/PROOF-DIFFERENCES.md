# Proof details

## Even gaps

[Definitions](Proofs/Definitions.lean) gives the order maps on vertices. [Faces](Proofs/Faces.lean) proves their composition rules. [Cancellation](Proofs/Cancellation.lean) expands the alternating sum on a simplex of dimension d + 2k + 2 + q. For a degree-d cocycle on the front and a degree-q cocycle on the back, the first d + 1 and last q + 1 terms each contribute the same signed pairing. The intervening 2k + 1 terms contribute its negative. Summing the resulting identity over a relative cycle gives zero because the back cocycle vanishes on the subcomplex. Taking the universal back cocycle with values in chains modulo relative boundaries kills every earlier layer. This computes directly the vanishing obtained from the constant coboundary in §2.

[Filtration](Proofs/Filtration.lean) uses rank-nullity for the field estimate. [Graded](Proofs/Graded.lean) constructs the quotient surjections over arbitrary commutative rings. [Length](Proofs/Length.lean) uses exact sequences for composition length.

## Shortening

[Average](Proofs/Average.lean) integrates one factor at a time, then takes the infimum over representatives at each step. For finite coefficients [Shorten](Proofs/Shorten.lean) instead sums over translations, counting surviving terms before cancellation.

[Center](Proofs/Center.lean) replaces Haar averaging in the p-adic argument by a finite induction. For weights of total mass W on p-adic integers, choose a residue class of mass V at least W/p. If the class contains the entire sample, its residue representative leaves distances at most 1/p. Otherwise subtract its representative and divide by p inside that class. Apply the induction hypothesis there and translate the center back. The contribution from inside is at most V/(p+1), and the rest contributes at most W−V. Their sum is at most pW/(p+1). [Padic](Proofs/Padic.lean) applies this to the evaluations of a cocycle on one chain with weights given by coefficient norms.

[Torsion](Proofs/Torsion.lean) starts with an integer one-cochain w such that δw = k a, where k is positive. Subtract the coboundary of the integer quotient of w by k. On each triangle the new value times k is the alternating sum of three remainders between zero and k−1. It is a multiple of k strictly between −k and 2k. This yields an integral representative with values zero and one, without constructing a connecting homomorphism.

## Duality and coefficients

[UniversalField](Proofs/UniversalField.lean) proves the absolute universal coefficient isomorphism by extending a linear functional from homology to chains modulo boundaries. A cocycle pairing to zero factors through the previous chain group by a second extension. This identifies the Betti numbers in [Betti](Proofs/Betti.lean). [MultiplyRank](Proofs/MultiplyRank.lean) identifies multiplication ranks by equality of the two kernels on cocycles.

In the twisted argument the front face begins in the fibre of vertex zero. A back-face evaluation at vertex e is a linear map on that fibre after transport from vertex zero to vertex e. [LocalPair](Proofs/LocalPair.lean) and [LocalRead](Proofs/LocalRead.lean) prove the cancellations with the transport factors. [GeneralLength](Proofs/GeneralLength.lean) gives the length bounds for arbitrary additive dimension functions.

## Complex projective space

The proof in §4 passes through real projective space and uses transfer. The code constructs a detecting cocycle and a cycle directly.

1. Lift every singular simplex in the space of rank-one projections to a continuous nonvanishing vector. Along a contraction of the simplex the times for which a lift exists form a nonempty clopen set. Uniformly close families of projections transfer a lift by applying one family to the other family's lift. See [ProjectiveLift](Proofs/ProjectiveLift.lean).
2. Choose a vector at each vertex and a reference lift on each singular edge. Assign each lifted edge a square root of the ratio of its endpoint coordinates. Start with a chosen root for the reference edge and correct by the endpoint ratio of a continuous square root of the change of lift. Such a square root exists on a simplex. Its sign ambiguity cancels in the ratio. On a triangle take the product along edges 01 and 12 divided by the value along 02. Its square is one. Changing the lift of the entire triangle does not change this sign. The tetrahedron identity makes the sign a binary cocycle. See [LiftPhase](Proofs/LiftPhase.lean) and [LiftTriangle](Proofs/LiftTriangle.lean).
3. Index the top simplices by n binary choices. In barycentric coordinates the first vector entry is the square of the first weight. Each consecutive pair x,y contributes ±(x+iy)² with the prescribed sign. Project each vector to its line. Switching one sign pairs the two corresponding facets, and reversing all signs pairs the facets opposite the first vertex. [JoinCycle](Proofs/JoinCycle.lean) proves cancellation in the singular chain group.
4. The n consecutive triangles in the cup formula give n bits. Each bit depends only on the prefix up to that position and reverses when its own input sign switches. [JoinWord](Proofs/JoinWord.lean) proves that the map on binary words is bijective. Exactly one simplex contributes to the n-fold cup evaluation. Augmentation and shortening prove nonvanishing and the lower bound. The cycle supplies the reverse inequality. See [JoinVolume](Proofs/JoinVolume.lean).

## Projective bundles

The inputs are the two geometric facts preceding Proposition 4.2 and injectivity of capping with the total class. [FibreTower](Proofs/FibreTower.lean) caps successively with the given cocycle and identifies each class with the cap by its cup power. [Fibre](Proofs/Fibre.lean) converts Leray–Hirsch independence into independence of cap images. In each complementary degree the relevant direct sum of base cohomology embeds into a single cap image. [Bundle](Proofs/Bundle.lean) counts each base degree once for each surviving power, preserving parity because the generating degree is even.

## Measured coefficients

[CrossBalance](Proofs/CrossBalance.lean) and [CrossDescend](Proofs/CrossDescend.lean) treat the two distinct balance relations and descent over a noncommutative ring. The filtration is applied to left modules with a nonnegative additive dimension function. [Measured](Proofs/Measured.lean) identifies the coefficient ideal with the ideal generated by its support projection using a pointwise partial inverse. The value on that projection is a hypothesis. [OrbitPush](Proofs/OrbitPush.lean) sends parametrized chains into the larger coefficient ring. [OrbitBound](Proofs/OrbitBound.lean) takes the infimum over integer-valued representatives. For an integral cycle on the quotient and a probability action, [BaseMass](Proofs/BaseMass.lean) constructs an admissible constant representative and bounds the integral mass infimum by the ordinary integral mass. These steps require no flatness theorem.
