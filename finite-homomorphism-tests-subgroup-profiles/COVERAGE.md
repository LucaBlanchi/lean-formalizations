# Proof guide and scope

The ten public theorems in [Solution.lean](Solution.lean) use the statements in [Challenge.lean](Challenge.lean). Numbering follows [the frozen manuscript](paper/main.tex).

## Theorem 1

`TwoProfiles.finiteTests` proves a five-way equivalence. The class of groups is specified by existence of a surjection to the fixed finite group Q with commutative kernel killed by m. A distinguishing test concludes ordinary group isomorphism, without requiring the isomorphism to preserve either surjection. A bound on test orders expresses finiteness of the list. Every finite list has such a bound and `FG.finite_list` gives finitely many representatives for each bound, by finite multiplication tables. Homomorphism counts are invariant under replacement by isomorphic groups via `hom_congr`.

The two counts are ordinary cardinalities of monoid homomorphisms between groups. The left family, right family and mixed family are compared with the prime-by-prime Sylow condition and a finite list of finite indecomposable modules over `MonoidAlgebra (ZMod m) Q`. The latter list covers every nonzero module without a nontrivial idempotent module endomorphism. The Sylow condition quantifies over all choices of Sylow subgroups.

* `Fibres` and `HomCount` recover injections and surjections by inversion over kernels and images. `Actions`, `Local` and `Pieces` give the decomposition and the local endomorphism argument for finite modules. `GroupRing` and `RepType` identify bounded orders of indecomposable actions with finite representation type.
* `Primary`, `Trace`, `Chain`, `Cyclic` and `Coinduce` prove the transfers and positive cases in Lemma 5. For the cyclic case a nilpotent operator and dual linear forms construct a commuting endomorphism with small image. `Characters`, `Jordan`, `Layers` and `Models` use a single nilpotent Jordan block of growing size for the negative cases. Its commuting idempotents are trivial. This variation supplies arbitrarily large indecomposables even in characteristic two.
* `Trim`, `Extension` and `Split` treat all extensions, including nonsplit ones. A section gives factor sets. Subtracting coordinates with identical action and factor tables leaves a bounded part supporting the extension and produces a semidirect product over a bounded base group.
* `Factors`, `Reverse`, `Compact`, `CountPoly` and `Positive` implement the counting argument of Lemma 4. Crossed homomorphisms count lifts. Restriction to abelian subgroups and inversion by image give the reverse counts. Both are polynomials with integer coefficients in prime powers of multiplicities of finite action tables. The Hilbert basis theorem is applied to differences in disjoint variable sets for each ordered pair of bounded bases.
* `Pigeon`, `Rigid`, `Probe`, `Blocks` and `Negative` give the obstruction. Integer dependencies yield equal counts. A common regular action makes the kernel characteristic under any candidate isomorphism. Distinct orders of indecomposable summands, detected by the local endomorphism argument, separate the examples. `TwoProfiles.counterexamples` quantifies over every bound on tests and every positive family size. All groups in a family have the same order and the extensions are split.

## Theorem 2

`TwoProfiles.siblings` uses a nonempty finite index type with pairwise non-isomorphic groups. The size inequality is multiplied by the positive denominator n(p−1) and expressed over the integers. Orders, nilpotency class two, exponent p² and the abelian subgroup of index p are explicit conclusions.

* `Minors`, `Match` and `Extend` compare finite-field relation spaces by the determinant bound of Lemma 6. `Unmark` and `Subspaces` pass to a permutation of all proper subspaces by cancelling equal numbers of markings. `DualMatch` uses a nondegenerate pairing on the extension field to transport the dual conditions.
* `Frame` models the free module over ℤ/p². `SiblingGroup`, `Central` and `Frattini` prove the group law, power and commutator formulas, including (4). `Transport` and `Forms` correct the pivot using its p-th power. This accounts for the extra term at p = 2.
* `Horizontal`, `TransportSub`, `Conjugacy`, `Arrangement` and `SubgroupMatch` construct a bijection on proper subgroups, including the trivial subgroup. It preserves isomorphism type, conjugacy in both directions, the Frattini subgroup and every term of both central series. `QuotientMatch` constructs a bijection indexed by nontrivial normal subgroups, including the whole group. Multiplicities are retained. `SmallTests` partitions by image and kernel to give equal counts when the group order does not divide the test order.
* `Identify` extracts the scalar intertwiner from a group isomorphism. `DegreeCount` counts degree-n elements in the field of order pⁿ by Möbius inversion. `Classes` bounds each isomorphism class by n(p−1) elements using roots of minimal polynomials. `Siblings` takes one representative per actual group isomorphism class.

## Corollary 3

For every ℓ ≥ 7 the least number κ of generators for the subgroup profile to distinguish all groups of order 2^ℓ satisfies ⌈ℓ/2⌉ ≤ κ ≤ ℓ.

* TwoProfiles.lower supplies counterexamples for every k strictly below the threshold.
* TwoProfiles.upper proves identification at k = ℓ by the doubling bound on generators.
* TwoProfiles.tuplePair supplies groups with matching profiles at n = ⌊(ℓ−1)/2⌋ and a bijection of ordered n-tuples preserving all word relations. This includes tuples with repeated elements. Preservation of the relations xᵢ xⱼ⁻¹ = 1 also detects distinct entries.

The test for T to be generated by at most k elements is a surjection from the free group on Fin k. Copies are actual subgroups isomorphic to T. Profile counts all such copies, with multiplicity. For the conversion from tuples to subgroups, each copy contributes exactly as many generating tuples as T. Cancelling this positive factor gives the equality of counts.

### Direct proof for the binary case

In K of size 2^n choose a primitive element a and b = a⁻¹. Use the group law

    (x,z,s)(y,w,t) = (x+y, z+w+√(xy)+s a y, s+t)

where the last coordinates lie in the prime field. The symmetric pairing uses inverse Frobenius, so that squaring on the abelian subgroup s = 0 identifies its two layers. Distinct and Primitive show that an isomorphism, even after adjoining an elementary abelian factor, would intertwine a and its inverse by an additive isomorphism. Up to scale this would make inversion additive, impossible in degree ≥ 3.

For each tuple with a nonzero bit choose one pivot. Use the pivot's first coordinate u as an origin on the other coset, leaving n−1 independent horizontal variables. Minors and Match give a bijection on these variables preserving all binary linear relations among them and their multiples by a or b. Indeed the ranks of the two systems agree by the degree bound on the determinants. Inclusion-exclusion then gives equality for exact relation sets.

Extend realizes each matched pair by a linear equivalence S. A quadratic correction to the vertical coordinate lifts S through the square map. Its existence follows by splitting a twisted elementary abelian extension. The pivot itself is changed by (1+b)⁻¹ S((1+a)u). Relations and Tuple verify that the resulting bijection on the group intertwines right multiplication by each of the chosen generators. It need not be a homomorphism on the entire group. This proves equality of the free-group kernels. If all bits vanish the products already agree. Appending a factor of order two gives the even case.

## Proposition 7

`TwoProfiles.planeTests` and `TwoProfiles.cyclicTests` quantify over any subgroup R of a finite group Q and surjection R → D, including the Sylow subgroups used in the paper. Field coordinates are arbitrary. Both the base groups H and the augmented groups G have explicit multiplication laws in `Basic` and `Induced`. The latter uses equivariant functions on Q with right translation, the finite-index function model of induction, plus c copies of the regular module. Orders and split extensions with kernel exponent dividing p or p² are conclusions.

For v the p-adic valuation of the order of the finite test group T, the two columns below apply to X = H and X = G. In Lean, v < l is written as failure of p^l to divide the test order.

| D | Maps T → X | Maps X → T |
| --- | --- | --- |
| Cₚ | v < 2n+1 | v < 2n+1 |
| Cₚ², odd p | v < 2n+2 | v < 2n+2 |
| C₂² | v < 2n−1 | v < 2n+2 |

* `Irr` constructs a root for each degree-n monic irreducible by embedding its root field. Every fibre of the minimal polynomial map has n elements. Thus n times the number of these polynomials equals the Möbius sum in Theorem 2. The tests agree for all elements of degree n. For **every** selection of one root per polynomial, the number of polynomials is bounded by the number of group types times |Aut Q| [Q:R].
* `PencilSimple` extracts an intertwiner on the two layers, proves indecomposability and recovers the minimal polynomial. `Cancel` cancels regular summands via counts of equivariant maps with prescribed kernel. `Components` bounds the number of possible indecomposable factors of the required size in the restriction. `PencilCount` counts the fibres over abstract group isomorphism classes, allowing twists by automorphisms of Q.
* `PlaneSize`, `PlaneRank`, `PlaneDelta`, `PlaneLift`, `PlaneSmall` and `PlaneLeft` match lifts for a fixed projection. The odd case uses a quadratic correction. In the binary case the square and commutator bound forces a proper horizontal image below the threshold. `CyclicLift` uses projection-preserving matches of proper subgroups.
* `Faithful`, `PencilKer` and `PencilRight` bound and transport the kernels of maps to abelian subgroups. `Double` and `Shapiro` decompose crossed homomorphisms into data on double cosets. `CoBasis` and `CoRight` transfer maps out via an explicit adjunction, passing to the largest subgroup of each abelian target stable under the prescribed conjugations. `ProdCounts`, `Quantitative` and `Families` combine both arguments with the regular summands.
* `TwoProfiles.sharpPair` gives a single pair attaining both minima at every n ≥ 6. The `Cut` modules construct the test subgroup of order 2^(2n−1) and show that an embedding into a second group would force one of six minimal polynomial relations. `Six` finds a parameter avoiding all six. `Minimal` and `Sharp` use inversion by kernels and images, so the conclusions concern actual distinguishing homomorphism counts. Each minimum includes existence of a test of exactly that order and agreement on every smaller finite group.

## Proposition 8

`TwoProfiles.powerMaps` works with the explicit multiplication law (3) on (ℤ/p²)ⁿ × ℤ/p, in arbitrary field coordinates, with n ≥ 2. Both multipliers can be any nonzero elements. The model is inhabited by the constructed groups, as shown by `model_iff`. A table correspondence is a bijection on conjugacy classes preserving powers, whose pullback identifies the sets of all ordinary irreducible character rows. Rows are traces of finite-dimensional irreducible complex representations.

`Rows`, `Separate` and `Table` prove character separation and preservation of central multiplication via Schur's lemma and semisimplicity of the regular module. In `Stabilizers` the p-th powers give the centre and the stabilizers for central multiplication detect the abelian subgroup. The resulting linear map carries the required lines to their partners. `Line` derives one global scalar and lifts the intertwiner to the group. `PowerMaps` transfers this to arbitrary realizations of the multiplication law.

## Limits

The formal targets cover the two main theorems, Corollary 3 and both propositions. The supporting lemmas are developed in the forms used by the proofs. The asymptotic commentary and historical comparisons are outside the statements.
