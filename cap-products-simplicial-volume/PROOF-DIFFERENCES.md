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

[Relative](Proofs/Relative.lean) repeats the extension argument on the pair. In the injectivity step a cocycle annihilating the cycle space factors through the previous chain group modulo the subcomplex. This produces a primitive vanishing on the subcomplex. Precomposing the second input of the dual-of-homology pairing with this isomorphism preserves the kernel on the first input and gives exactly the Alexander–Whitney sum.

In the twisted argument the front face begins in the fibre of vertex zero. A back-face evaluation at vertex e is a linear map on that fibre after transport from vertex zero to vertex e. [LocalPair](Proofs/LocalPair.lean) and [LocalRead](Proofs/LocalRead.lean) prove the cancellations with the transport factors. [GeneralLength](Proofs/GeneralLength.lean) gives the length bounds for arbitrary additive dimension functions.

## Complex projective space

The proof in §4 passes through real projective space and uses transfer. The code constructs a detecting cocycle and a cycle directly.

1. Lift every singular simplex in the space of rank-one projections to a continuous nonvanishing vector. Along a contraction of the simplex the times for which a lift exists form a nonempty clopen set. Uniformly close families of projections transfer a lift by applying one family to the other family's lift. See [ProjectiveLift](Proofs/ProjectiveLift.lean).
2. Choose a vector at each vertex and a reference lift on each singular edge. Assign each lifted edge a square root of the ratio of its endpoint coordinates. Start with a chosen root for the reference edge and correct by the endpoint ratio of a continuous square root of the change of lift. Such a square root exists on a simplex. Its sign ambiguity cancels in the ratio. On a triangle take the product along edges 01 and 12 divided by the value along 02. Its square is one. Changing the lift of the entire triangle does not change this sign. The tetrahedron identity makes the sign a binary cocycle. See [LiftPhase](Proofs/LiftPhase.lean) and [LiftTriangle](Proofs/LiftTriangle.lean).
3. Index the top simplices by n binary choices. In barycentric coordinates the first vector entry is the square of the first weight. Each consecutive pair x,y contributes ±(x+iy)² with the prescribed sign. Project each vector to its line. Switching one sign pairs the two corresponding facets, and reversing all signs pairs the facets opposite the first vertex. [JoinCycle](Proofs/JoinCycle.lean) proves cancellation in the singular chain group.
4. The n consecutive triangles in the cup formula give n bits. Each bit depends only on the prefix up to that position and reverses when its own input sign switches. [JoinWord](Proofs/JoinWord.lean) proves that the map on binary words is bijective. Exactly one simplex contributes to the n-fold cup evaluation. Augmentation and shortening prove nonvanishing and the lower bound. The cycle supplies the reverse inequality. See [JoinVolume](Proofs/JoinVolume.lean).

### Uniqueness of the fundamental class

[Fundamental](Proofs/Top/Fundamental.lean) turns the support calculation into the exact mod-two volume by proving that the whole top homology group has just two elements. It also treats n = 0 by augmentation. The argument works with singular chains throughout.

1. [Cone](Proofs/Top/Cone.lean) uses the quotient from the cylinder on a simplex to the next simplex. A contraction of a region therefore fills every positive-dimensional cycle in it. [Subdivide](Proofs/Top/Subdivide.lean) and [Homotopy](Proofs/Top/Homotopy.lean) use this construction in standard simplices to define barycentric subdivision and its chain homotopy to the identity.
2. [Mesh](Proofs/Top/Mesh.lean) controls oscillation of affine functions. Subdivision in degree m contracts the bound by m/(m+1). The Lebesgue number lemma gives small chains for any two-set cover whose relative interiors cover.
3. [Mayer](Proofs/Top/Mayer.lean) proves the top-degree part of Mayer–Vietoris by splitting the subdivided cycle. The boundary of either part is a cycle in the intersection. If its class vanishes, the original cycle fills whenever both pieces have vanishing homology in that degree. When the overlap is disconnected and one component is a retract of a piece, the other component suffices to test this vanishing.
4. Normalize at a nonzero coordinate in a family of r standard affine charts. Their intersection has r−1 punctured complex coordinates. Split each punctured plane into two star-shaped sectors whose overlap has two separated components. One component is a retract by replacing the real part x of x+iy by max(|x|,|y|). Induction gives vanishing above degree r−1 and at most two classes in degree r−1. Finally [Space](Proofs/Top/Space.lean) inducts on the number of charts in a union to give the asserted bound at degree 2n.

### Poincaré duality for complex projective space

The intersection of a new chart with a union of k previous charts is a coordinate region where at least one of 2k real coordinates is nonzero. [Below](Proofs/Top/Below.lean) splits this region along one real coordinate. The two sides are contractible. Their overlap has one fewer constrained coordinate. This gives vanishing of reduced homology below degree 2k−1. [Parity](Proofs/Top/Parity.lean) then moves cycles of degree less than 2k off the new chart. Induction gives vanishing in odd degrees and at most one independent class in any degree. In complementary even degrees the triangle product on the explicit cycle factors into the two powers of the degree-two generator. Their pairing is one. [Duality](Proofs/Top/Duality.lean) uses evaluation duality to conclude that the cap product is an isomorphism in all degrees.

## Projective bundles

The inputs are the two geometric facts preceding Proposition 4.2 and injectivity of capping with the total class. [FibreTower](Proofs/FibreTower.lean) caps successively with the given cocycle and identifies each class with the cap by its cup power. [Fibre](Proofs/Fibre.lean) converts Leray–Hirsch independence into independence of cap images. In each complementary degree the relevant direct sum of base cohomology embeds into a single cap image. [Bundle](Proofs/Bundle.lean) counts each base degree once for each surviving power, preserving parity because the generating degree is even.

## Measured coefficients

[CrossBalance](Proofs/CrossBalance.lean) and [CrossDescend](Proofs/CrossDescend.lean) treat the two distinct balance relations and descent over a noncommutative ring. The filtration is applied to left modules with a nonnegative additive dimension function. [Measured](Proofs/Measured.lean) identifies the coefficient ideal with the ideal generated by its support projection using a pointwise partial inverse. The value on that projection is a hypothesis. [OrbitPush](Proofs/OrbitPush.lean) sends parametrized chains into the larger coefficient ring. [OrbitBound](Proofs/OrbitBound.lean) takes the infimum over integer-valued representatives. For an integral cycle on the quotient and a probability action, [BaseMass](Proofs/BaseMass.lean) constructs an admissible constant representative and bounds the integral mass infimum by the ordinary integral mass. These steps require no flatness theorem.

## Finite L² comparison and the Euler bound

The proof in [Trace](Proofs/Trace) uses a projection argument specific to finite matrices. It works for a unital star-algebra map between concrete complex von Neumann algebras preserving vector states. The source vector is cyclic and the target vector is separating. The target carries an additive dimension normalized on the images of idempotent matrices by the diagonal vector trace. The source needs no dimension function for the measured estimate.

* For a matrix a, write W for the closed span of its operator columns applied to Hilbert vectors. The orthogonal projection p onto Wᗮ commutes with the diagonal action of the commutant. Indeed W is invariant under that action and its adjoint. The double commutant property puts each block of p in the source algebra. The [matrix calculation](Proofs/Trace/Matrix.lean) gives p² = p and pa = 0.
* Equality of vector states extends the orbit map to an intertwining Hilbert isometry T. A row x over the target with x f(a) = 0 defines a continuous map from the source direct sum by summing xᵢ T zᵢ. It vanishes on W, hence equals its composition with p. Testing single coordinates on the cyclic vector and using separation gives x = x f(p). Thus [both algebraic kernels](Proofs/Trace/Kernel.lean) are generated by the same idempotent before and after extension.
* For consecutive differentials a and b, the harmonic operator is the horizontal concatenation of b and a*. Its columns span the directions orthogonal to the joint kernel of b* and a in the column representation. The projection trace therefore computes reduced Hilbert cohomology. On algebraic rows, multiplication by a* is injective on the image of a by positivity of sums of squares. Interchanging the two gives the reverse dimension inequality. Restricting multiplication by a* to the kernel of b still gives the full image dimension since this kernel contains the image of a. Rank-nullity and finite cancellation now give [the cohomology comparison](Proofs/Trace/Harmonic.lean), even when Hilbert images are not closed.
* In [Model](Proofs/Trace/Model.lean) the alternating sum telescopes using the incoming and outgoing image dimensions. [Euler](Proofs/Trace/Euler.lean) separates the parities. [Mass](Proofs/Trace/Mass.lean) derives the trace law from the vector state on characteristic functions and transfers the parity bounds. Taking both infima over any common nonempty index set proves the family estimate.

This argument avoids general flatness and uses neither a source separation hypothesis nor a spectral approximation theorem.
