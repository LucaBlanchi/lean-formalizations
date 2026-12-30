# Proof differences

## Two generators

In the [manuscript](paper/main.tex), Lemma 21.1 first realizes generators as commutators using HNN extensions. Here the first overgroup is the full wreath product W(P) = P^ℤ ⋊ ℤ. Let s shift right by one. For each p in P the function z(j) = p^(−j) satisfies `[s,z](j) = p` at every coordinate. The second wreath product W(W(P)) contains the two-generator subgroup built using §7. The first overgroup can be uncountable. The two-generator subgroup is the image of the free group on two generators.

[Digits](Proofs/Digits.lean) proves the single-residue commutator calculation in each base b ≥ 5, including termination at negative integers. [Wreath](Proofs/Wreath.lean) multiplies the translated pulses over one period to recover a diagonal copy. [Mean](Proofs/Mean.lean) constructs a translation-invariant norm-one mean on bounded integer sequences via an ultralimit of Cesàro averages. Its extension to unbounded sequences serves only to express linearity. [DoubleMean](Proofs/DoubleMean.lean) applies the mean twice to extend bounded homogeneous cochains with norm at most one, then restricts to the two-generator subgroup. The deflation input is needed only for the subsequent passage to the free group.

## The family on the cover

Instead of cutting off the derivative in §21.2, [Profile](Proofs/Profile.lean) uses

    w(r,R,t) = (R² + t²)^(r/2),    0 < r < 1,    R ≥ 1.

The derivative in t has absolute value at most R^(r−1). By symmetry and the mean value theorem, |w(r,1,t) − w(r,R,t)| ≤ R−1 everywhere. Hence the difference has a bounded primitive after integration, and the differential of the omitted term tends to zero in norm. On each translate of the fixed level cycle the bound |w(r,1,j+t) − j^r| ≤ |t|+1 for j ≥ 1 suffices. The resulting O(1) period error is weaker than the paper's O(j^(r−1)) on a single level and still negligible compared with j^r. [Periods](Proofs/Periods.lean) gives the finite-support argument by dividing by the largest power and taking limits.

[Raw](Proofs/Raw.lean), [Homotopy](Proofs/Homotopy.lean) and [Orbit](Proofs/Orbit.lean) use a bounded chain homotopy obtained by induction, coning from the first vertex. This replaces the explicit prism formula and its sharp norm bound. The same homotopy construction applies to the equivariant averaging operator used in the FPS input.

## Exact cohomology

[Projection](Proofs/Projection.lean) uses Hahn–Banach to extend the quotient map of a finite-dimensional subspace into its own Hausdorff quotient. An algebraic retraction is adjusted to agree with the resulting continuous map modulo seminorm zero. In [Normalize](Proofs/Normalize.lean) a linear filling of the image of the boundary is extended algebraically to all chains. Only evaluations on the finite test list have to be bounded. In [Section](Proofs/Section.lean) the projection kills the ambiguity from ordinary cocycles as actual vectors, including vectors of seminorm zero.

[Full](Proofs/Full.lean) proves the zero-seminorm comparison by algebraic splitting on chains. [FPS](Proofs/FPS.lean) works in the full homogeneous model. The correction after alternation is proved from equivariance, preservation of vertices and commutation with the chain differential, rather than assuming an identification on cohomology. The construction does not use vanishing of the ordinary cohomology of the subgroup.

## The three diagonal subgroups in §4

The new results in this part are independent of all assumptions for §21. The cochain assertion is in [Star](Proofs/Star.lean), and the class-level assertion is in [Ordinary](Proofs/Ordinary.lean).

1. [Branches](Proofs/Branches.lean), [Tree](Proofs/Tree.lean) and [TreeSum](Proofs/TreeSum.lean) work directly with free product words and vertices represented by cosets. The two opposite branches argument reduces to a first-syllable calculation.
2. On the centre, [Selective](Proofs/Selective.lean) sums over every possible omitted argument. A projected repetition makes the corresponding summand zero. Contributions are doubled relative to the paper, and the normalization is division by six. [DiagonalCancel](Proofs/DiagonalCancel.lean) proves peripheral vanishing with the signs of both deletions. [Supports](Proofs/Supports.lean) and [NormCorrection](Proofs/NormCorrection.lean) exploit an extra cancellation. In degree at least four, for two distinct types of supporting face, at least two of the projected arguments in one correction must coincide. In degree three each of the four faces costs at most one unit, and a nonzero correction leaves at most two raw terms. [Marked](Proofs/Marked.lean) proves vanishing for the exceptional triple of edges at degree three.
3. [Amalgam](Proofs/Amalgam.lean) through [Centers](Proofs/Centers.lean) replace the Bass–Serre tree with a direct calculation on the two subgroups of a Mathlib pushout. The orbit measure in [DirectionsOrbit](Proofs/DirectionsOrbit.lean) uses one double coset representative and the full finite orbit of possible left factors. [Independent](Proofs/Independent.lean) proves the face and permutation identities of independent averaging. An alternating cochain can contribute only if the projection sets are distinct. Another contributing centre would force every entry but at most one into a common peripheral coset. This proves contractivity. For primitives, only full-coset vanishing holds, and each other centre must be determined by one of the tuple entries. Thus [Gluing](Proofs/Gluing.lean) uses the sufficient, nonsharp bound of one plus the tuple length at each step. The three leaves are adjoined in sequence rather than at once. Unbounded primitives also give finite sums at each tuple.
4. [Signed](Proofs/Signed.lean) constructs the actual signed permutation average on chains by decomposing permutations at a fixed deleted position. [Evaluate](Proofs/Evaluate.lean) proves the chain identity, equivariance and norm bound and uses the homotopy from §21. [Isometry](Proofs/Isometry.lean) descends the linear extension through bounded coboundaries. The right inverse is on the full bar quotient, with no closure taken. The argument for ordinary coboundaries uses the algebraic dual and does not assume the existence of bounded primitives.

## Compression in §7

The target `perfect_compression` isolates the transfer argument before perfectification and finite presentation. It needs no recursive enumeration and requires only perfectness. It does not construct a presentation.

1. Instead of the two independent pairs of generators in the paper, [Duplex](Proofs/Duplex.lean) places both channels in one wreath product with a shared shift and a shared letter. [Frequencies](Proofs/Frequencies.lean) isolates a chosen commutator in one channel and suppresses the other by imposing a second congruence on the offset. The larger bases 11 and 13 allow the suppressing distance. Multiplying translates recovers the constant commutator separately on each channel. Products of commutators suffice by perfectness.
2. [LocalModel](Proofs/LocalModel.lean) observes that a relation on this particular perfect-group model holds in every sufficiently deep periodic approximation. In the exceptional residue class retain the depth truncation evaluated at the residue itself. Each finite set of offsets meets at most one unresolved offset at a given residue. An integer representative can be chosen to realize that unresolved value, keeping all other values unchanged. [Charts](Proofs/Charts.lean) extracts the finite coordinate maps and their eventual identities.
3. [IntegralBar](Proofs/IntegralBar.lean) averages without denominators and uses the coprimality of the two degrees. It proves reflection of boundaries before taking cycles or homology. [RealTransfer](Proofs/RealTransfer.lean) identifies the real boundary with that of the normed model and proves the distance formula directly on arbitrary finite chains.
4. [Ultralimit](Proofs/Ultralimit.lean) uses one algebraic extension of an ultralimit on sequences, even when extending unbounded cochains. This suffices because the required identities hold eventually. The operator is contractive on bounded cochains and carries an ordinary primitive to an ordinary primitive.
5. For the stable commutator length statement we prove equality of all dual evaluation sets, without assuming any comparison theorem in Lean. On the cyclic kernel the algebraic sequence functional extends a homogeneous quasimorphism at the same defect bound D. On the whole group we homogenize and initially obtain a coarse bound. [Defect](Proofs/Defect.lean) reduces a pair to one with second entry in the kernel by the Euclidean algorithm on shift exponents. The absolute value on the commutator is unchanged, so all commutators cost at most D. The word $x^3 y^3 (xy)^{-3}$ is conjugate to the commutator of $xy^{-1}$ and $x^2y$. Applying the coarse boundedness and taking suprema gives $3d ≤ 2d + D$ for the actual defect d. Thus the original bound survives homogenization.

## Finite presentation in §4

[FiniteControl](Proofs/FiniteControl.lean) proves a criterion for finitely generated groups. A family of maps into varying groups that eventually respects every fixed multiplication can be replaced by genuine homomorphisms eventually agreeing on every fixed element if and only if the domain is finitely presented. One direction uses its finite relations. The converse uses the quotients by finite subsets of the kernel of a free presentation.

[CentralLift](Proofs/CentralLift.lean) and [PairControl](Proofs/PairControl.lean) replace the five-term sequence. Consider generators for two commuting copies. If their diagonal has been corrected, then eventually each word in the relations of one copy evaluates in the centre of its image. The graph of this word map together with the original presentation is a central extension. Splitting it gives a correction on every fixed commutator, hence on every fixed element by perfectness. [StarControl](Proofs/StarControl.lean) applies this to each pair of factors and joins the corrected maps by the universal property of the amalgams. No embedding or malnormality is needed for this assertion.

## Integral splitting and real cost in §4

[CosetDerivative](Proofs/CosetDerivative.lean) replaces a Mayer–Vietoris argument by an explicit chain map. Write G for one amalgam with centre H and edge S in H. A crossed homomorphism D to the functions on G has value zero on the leaf and the difference of the indicator functions of hS and S on a central element h. The universal property constructs D by an affine permutation action. On H, adding the indicator of S to D(x) gives the indicator of a single left coset of S. This follows by induction on right multiplication by elements of H and the leaf. The same induction gives support of D(x) in a finite union of left H-cosets.

[Selectors](Proofs/Selectors.lean) chooses a representative of that single coset equivariantly under H. [ChainTrace](Proofs/ChainTrace.lean) projects a tuple at every centre. Every chain map killing tuples in one coset of S can now be extended by summing these evaluations. A common finite support works for all the faces of the same tuple. No averaging or division is necessary. [Split](Proofs/Split.lean) starts with the difference of two chain maps agreeing on each peripheral subgroup. The composite with the original embedding is the identity minus the constant map, so adding the constant map back gives a genuine chain retraction, also in degree zero.

[DualCost](Proofs/DualCost.lean) uses Hahn–Banach on the seminormed quotient by real boundaries. A cocycle of norm at most one detecting the cost lifts contractively, and the difference on restriction is a bounded coboundary. This proves equality of the infima on cycles without assuming they are attained.

## The shear construction in degree three

The extension used in §8 applies even to countable groups with nonzero abelianization. In [Shear](Proofs/Shear.lean) let N be the free product of the group D with the free group on symbols z(x), x in D. The shear S fixes D and sends z(x) to x z(x). In N extended by the infinite cyclic action of S, each x is a single commutator. Retractions of N onto D send z(x) to successive powers of x. A translation-invariant mean on the integers, extended linearly to all functions, gives a contracting cochain extension.

That extension of the mean need not preserve translations on unbounded functions. Applied to an ordinary primitive, the failure of shear invariance is an ordinary 2-cocycle vanishing on D. [Triangle](Proofs/Triangle.lean) splits its central extension by the free product property. [Telescope](Proofs/Telescope.lean) integrates the resulting 1-cochain along the new integer coordinate. Subtracting its coboundary makes the primitive invariant without changing the bounded differential. This proves ordinary exactness of the extension in degree three. [Bridge](Proofs/Bridge.lean) then uses the subgroup of the wreath product admitting periodic models. [Signal](Proofs/Signal.lean) evaluates universal words for each marked commutator in two generators.

## Theorem D. A recursive presentation and a geometric estimate

The proof in [Volume](Proofs/Volume) uses the following steps to §8.

1. Instead of invoking three-manifold results, work in the mapping torus of the automorphism of the free group on a,b sending them to aba,ba. It fixes the commutator c. The stable letter t and c give a commuting pair. In [Straighten](Proofs/Volume/Straighten.lean) every real 2-cocycle has zero antisymmetric evaluation there, by splitting over the free group and testing an additive function on c. Algebraic separation gives a filling. The same holds for all positive powers of t.
2. To estimate its cost, use the ideal tetrahedron volume. The analytic proof establishes the bounded Bloch–Wigner function, its five-term identity and strict positivity at the regular shape. [Holonomy](Proofs/Volume/Holonomy.lean) and [Twist](Proofs/Volume/Twist.lean) implement the matrices on complex pairs. Integrating a 3-cocycle along reduced paths gives a primitive on the free group. The change under the automorphism has a primitive q. Summing q along orbits yields an ordinary primitive on the mapping torus with bounded differential. [Cusp](Proofs/Volume/Cusp.lean) computes q(c) exactly. After adding a coboundary the primitive is alternating, so on the averaged torus for tⁿ and c its value is −2n D(exp(iπ/3)). Our averaged torus is one sixth of the integral cycle of §8. This suffices for a linear lower bound and avoids needing an optimal volume bound.
3. [Relations](Proofs/Volume/Relations.lean) specifies a computably enumerable list of relations on two generators. Each index i names five fixed words. The first pair always commutes. If a partial computation produces d, the remaining words define a map of the mapping torus taking the peripheral pair for exponent L(d+1)+1 to the first two words. L is fixed so every filling costs at least d. The non-effective construction in [Wiring](Proofs/Volume/Wiring.lean) only supplies a representation of this presented group. Pulling back cochains through it, and testing them on the specified copies, recovers the required evaluations.
4. Instead of deciding whether an integral class vanishes, use finite generation of integral H₂ for each fixed target. Every integral 2-cycle is a sum of a boundary and a chain supported on finitely many fixed atoms. Search for any such expression using positive certificates. A primitive of a bounded exact cocycle is bounded on these atoms, and on boundaries its evaluation is bounded by the written mass of a filling times a constant. Consequently the values of the primitive on the images of the averaged tori have a total computable integer majorant g. The constants may depend on the target, map and primitive. [DiagonalCode](Proofs/Volume/DiagonalCode.lean) supplies, for each coordinate and integer n, an index at which the output is (n+1)(g(i)+1). [Distance](Proofs/Volume/Distance.lean) uses these tests to prove the norm inequality in the unreduced quotient.

The older non-effective proof for arbitrary countable target families remains as an auxiliary result. The public target uses the recursive presentation directly.

## Section 13. A direct shift defined by discrepancy bounds

For either kind of row v at index j, set its slack to the sum over i ≤ j of
|v(i)| (1 + j R(i)). Impose all transition equations, the primary box
bounds R, the auxiliary box bounds given by the transition slacks, and the
strip inequalities on sums over every finite time interval with one strip
slack per interval. This is a closed shift in a compact product.

A window of length n recording the first n columns and the last auxiliary
endpoint extends exactly when it passes the restrictions through row n−1.
Extend primary columns by zero off the window. Keep the recorded auxiliary
columns constant before and after the window, and take cumulative sums of
the new transition rows for the remaining columns. Every row j ≥ n has
enough slack to absorb the entire window. Thus the finite test is exact.
For a list of arbitrary prescribed symbols, translate it to the interior of
a sufficiently large window and enumerate all bounded completions. Both
algorithms are Lean functions, using only the supplied data.

Integration of the transition equations against an invariant probability
annuls every transition row. Division by growing interval lengths removes
the strip slack. In the converse direction take increments of floors of t y
for the primary coordinates and transition rows applied to the floors for
the auxiliary coordinates. The discrepancy on any interval is bounded by
the sum of the absolute coefficients of the row. A translation-invariant
mean on the orbit, followed by the Riesz representation theorem, gives the
invariant Borel probability. This argument avoids the extra orbit-closure
and exceptional-orbit analysis of the archived proof.

## Theorem B, necessary conditions

In [WordFinite](Proofs/WordFinite.lean) we give an algebraic proof of finite generation of H₂. Quotient the group of integral 2-chains by 3-boundaries. The value of the universal 2-cocycle on a pair of elements is its bar cell in this quotient. Pass to further quotients by the spans of finite sets of such cells. The resulting central extensions split on every prescribed finite list of products once the set is large enough. Finite presentation gives a global splitting for one of them. The 2-cocycle is then a coboundary, hence zero on **all** cycles. Thus H₂ lies in the span of finitely many cells and is finitely generated by Noetherianity.

The cycle names encode a signed list of bar simplices and a certificate that the boundary vanishes. Invalid codes denote zero. We verify equality of group words by products of conjugates of relators, and equality of chains by permutations of positive and negative lists. All tests are primitive recursive in the input and the witnesses. The existence of witnesses is only semidecidable.

For the strict upper cut of the real cost of x, exhibit integral chains y,z and a positive integer d with d x − ∂y = z. A signed list for z of length less than d times the bound suffices. Conversely round the coordinates of d times a real filling on its finite support. Its boundary changes by a bounded amount independent of d before division. Cancel opposite signs in the residual chain. Enumerating all certificates and retaining running minima gives the primitive recursive approximants in [WordLimit](Proofs/WordLimit.lean). [WordGenerators](Proofs/WordGenerators.lean) applies this to arbitrary finite expressions in the enumerated cycles.

## Recovering integral relations in the shift

[ShiftRows](Proofs/ShiftRows.lean) places every witnessed relation and every upper bound in a sufficiently late row. The alphabet bound of each primary coordinate is at least one, even when its seminorm vanishes. The invariant averages give exactly the polar body of the seminorm. [ShiftPolar](Proofs/ShiftPolar.lean) extends a dominated character from a cyclic subgroup using the intersection of real intervals for each new generator and Zorn's lemma. Hence every signed expression attains its prescribed maximum.

The following extra conclusion does not use a positive lower bound for the seminorm. Write fᵥ for the primary integer observable attached to a word v. A relation k v = 0 with k positive gives a height whose increment is k fᵥ. Integer division of the height by k gives a transfer for fᵥ. If v is a multiple of m modulo torsion, represent its quotient by a word up to torsion, then subtract m times this word to obtain a transfer modulo m.

Conversely, an integral transfer modulo m depends on only finitely many columns by compactness, say the first n. A single pulse of size at most one in each coordinate is admissible between two constant height states whenever the heights fit and the differences are the required jumps in the first n rows. Higher columns are free to adjust, since they do not affect the endpoint values. Taking limits in both time directions, the change in the transfer equals the value of v on the pulse modulo m.

Take an integer vector w annihilating the first n transition rows, supported on finitely many indices. Join zero to w by the successive differences of the coordinatewise floors of t w/d for t from 0 to d, with d larger than every absolute entry of w. Rounding keeps the heights within their margins and each pulse has size at most one. The heights return to their initial values. Summing the congruences gives v(w) = 0 modulo m.

In the torsion-free quotient, the subgroup generated by the first n names and the names occurring in v is free of finite rank. Its integral characters, extended by zero on the other **indices**, supply such vectors w. Each basis coordinate of v is therefore divisible by m. For m = 0 this means that every coordinate vanishes. [ShiftLattice](Proofs/ShiftLattice.lean) and [ShiftCoinvariants](Proofs/ShiftCoinvariants.lean) give the proof for all m together.
