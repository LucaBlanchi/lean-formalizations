# p-Adic approximation of Betti numbers and torsion in non-normal towers

Lean 4 proofs of the cellular versions of **Theorems 1 and 2**, all three
sharpness calculations and the transitive criterion of §3 in
[the preprint](https://hexagonmath.org/abs/2612.03378v1).
See [paper/main.tex](paper/main.tex) and [paper/snapshot.json](paper/snapshot.json)
for the exact source. The declarations in [Challenge.lean](Challenge.lean)
and [Solution.lean](Solution.lean) are in the namespace NonNormalTower.

## Theorem 1 and the transitive criterion

Fix a prime p, a group Γ and a dense homomorphism φ from Γ to a compact
group E. A **Window** gives two successive cellular coboundary matrices on
the universal cover with zero composite. Index types I,J,K label the
cells in the three degrees. Only J, the middle degree, must be finite.
Each row lists triples (i,g,z) with g in Γ and z an integer. The
corresponding term in the coboundary on a sheet y is z times the cochain
on the cell i at g·y. Degrees outside the window play no role.

For every open H of E, the sheets are the left cosets Γ/φ⁻¹(H). Cohomology
means the actual kernel of the upper matrix modulo the image of the lower
one. The identity of consecutive coboundaries with zero on each cover,
transfer, finite generation, finiteness of torsion and existence of
the common normal limits are proved. No identification of dimensions
with orbit counts, or convergence hypothesis on the normal chain, is used.

For Theorem 1 take an embedding of a group U into E and a descending
filtration D starting at U. Its images in E are open and separate the
identity. The axioms in Filtration are the p-power step, exact roots
and the shifted commutator inclusion of §2. For every H contained in
the image of D d, the errors from the common limits in ℤₚ are divisible
by the following powers of p.

| Cellular target | Coefficients and invariant | Exponent |
| --- | --- | --- |
| cellular_rational | Dimension over ℚ | d |
| cellular_prime | Dimension over 𝔽ℓ for a prime ℓ ≠ p | vₚ(ord modulo p^(d+1) of ℓ) |
| cellular_torsion | Order of the full torsion submodule over ℤ[1/p] | d+1 |

CompactEstimate expresses divisibility by all p-powers dividing the
specified integer, and convergence for every descending open chain
with trivial intersection. No normality of U or H is required.

For §3 the ambient group has a dense finitely generated subgroup. Virtual
says that open normal subgroups separate points and some open subgroup
has p-group image in each finite continuous quotient. VirtualBasis is
a descending cofinal normal chain starting in such a subgroup. A discrete
action is represented as a disjoint union of transitive actions E/Lᵢ.
We allow repetitions and an arbitrary index type. Admissible requires
the stabilizers to be open and each open subgroup to have fixed points
in only finitely many of the orbits. This is equivalent to finiteness
of the fixed set since each orbit is finite. We sum the contributions
as unordered p-adic sums.

| Target | Claim |
| --- | --- |
| virtual_basis | Existence of a normal chain of the required kind. |
| normal_criterion, basis_tests | All descending open normal chains with trivial intersection, in particular the chosen basis, pass the transitive test. |
| cardinality_criterion | Summability of orbit sizes and equivalence of the uniform coset test with approximation for every admissible action. |
| transitive_criterion | General compact case, with summability included in the approximation assertion. |
| criterion_rational, criterion_finite, criterion_torsion | The test suffices for all three cellular invariants, even on sequences without nesting. The finite-field statement allows arbitrary cardinality coprime to p. |

### Proof map for §§2–3

* CellularSystem, CellularCover, DenseCover and DenseTransport push the
  incidence matrices to E, identify the two coset models by density and
  realize cover cohomology on invariant cochains. Finiteness proves
  that an individual torsion generator over ℤ[1/p] already generates
  a finite additive group. The whole torsion subgroup is finitely generated
  by Noetherianity.
* Deck takes one equivariant differential into a module of cocycles.
  Its downstairs quotient is the cohomology of invariants. DeckRestriction,
  Transfer and DeckQuotient reduce to finite group actions. Both cocycle
  representatives and coboundary witnesses are averaged. TorsionCoeff
  compares full module torsion with the prime-to-p additive subgroup.
* Cyclic and Moving prove finite_set_bound by considering the moving part
  of a central element at the last nontrivial level. Representation and
  OrderGrowth use cardinalities and prove unbounded p-valuation of the
  multiplicative orders. Rational, Intersection and Totient avoid a
  decomposition into simple modules by intersecting with the kernel of
  g−1 and computing the lost dimension over a cyclotomic field.
* UniformStage, Uniform, UniformLimit and UniformCompact prove
  rational_approximation, prime_approximation, torsion_approximation and
  compact_descent for arbitrary equivariant cochains under the indicated
  finiteness assumptions. Ambient restricts along the uniform subgroup.
  CellularEstimates and DenseFinal discharge the finiteness assumptions
  and give the three cellular statements above.
* SmallOpen, Admissible, Escaping and Criterion prove the equivalence.
  The failure sequence is triangular. Earlier orbits satisfy the
  congruence and later ones have no fixed points. Comparing with the
  convergent partial sums isolates the failing term. AllFinite passes
  from transitive tests to arbitrary finite actions. Virtually,
  NormalBasis and Cardinality prove the normal test and summability.
* InvariantLattice, ResidueMove and ResidueFixed give an alternative to
  the Dirichlet-prime argument in §3. Choose an invariant lattice also
  containing a basis of the fixed subspace. Reduce modulo q=p+1.
  Torsion freeness gives injectivity on fixed lattices after reduction.
  Averaging and Bézout give surjectivity. Thus the relevant cardinalities
  are powers of q even though q may be composite. TestStage, TestLimit
  and TestFinal prove transitive_rational, transitive_finite and
  transitive_torsion for equivariant cochains. CellularTest and DenseFinal
  specialize these to actual coset covers.

### Sharpness in §2

* CyclicBasis proves cyclic_model for the additive group of ℤₚ, written
  multiplicatively in Lean. Reduction modulo pⁿ gives the levels of index pⁿ.
* SharpStep, SharpTorsion and SharpCovers prove sharp_rank and
  sharp_torsion for the integral cellular models of the torus summands
  and the degree-A mapping torus. Here A is 1+p for odd p and 5 for p=2.
  The exceptional cubic term at p=3 and n=0 is included. SharpLocal proves
  sharp_coefficients for the actual rational and localized invariants.
* SharpField proves sharp_prime by lifting the matrix of multiplication
  by a primitive root in a finite field. SharpCycle proves sharp_bouquet
  directly on degree-two cochains, vectors on the cyclic set of sheets
  satisfying x(i+1)=M x(i). The transpose of M acts on homology.
  Evaluation at zero identifies the kernel, yielding the prescribed
  jump, p-adic limit and exact divisibility.

## Theorem 2

Fix a prime p. The presentation has one pair x,t and one relation
t x = x^A t for each of the following degrees A:

* A = 1 (the torus) for every p,
* A = 1 + p²(1+p) for odd p,
* A = 81 and A = 49 for p = 2.

Γ is the free product of these presented groups. G is its pro-p completion,
defined as the closure of the diagonal image in the product of **all**
discrete finite p-group quotients Γ/N. The proof shows the map is injective.
For open H in G let Y be the left coset space of the inverse image of H in Γ.

Use left permutations on Y. A lifted cell indexed by y starts at t⁻¹y.
The paths (x,t) and (t followed by A copies of x) have the same endpoints because
t x = x^A t. Thus for cochains a on the x-edges and c on the t-edges the
cellular coboundary at y is

    a(t⁻¹y) + c(x t⁻¹y) − c(t⁻¹y) − Σ_{0 ≤ j < A} a(x^j y).

The factors use disjoint edges and cells. The product of these integral
cokernels is Htwo. Define b as its ℤ-rank and T as the number of elements
killed by some integer coprime to p. The definitions contain the actual
differential. Neither orbit counts nor a formula for the torsion are assumed.

Every descending sequence of open normal subgroups with trivial intersection
has (b,T) converging p-adically to (0,1). Over all descending open chains
with trivial intersection the exact joint spectrum is ℤp × (1 + pℤp).
Every pair occurs along non-normal Hᵢ with [Nᵢ:Hᵢ] = p for open normal Nᵢ
satisfying Nᵢ₊₁ ≤ Hᵢ ≤ Nᵢ and intersecting in the identity. Even the targets
modulo p^(i+1) can be chosen independently at each i ≥ 0.

| Target | Claim |
| --- | --- |
| residual_p | Residual p of Γ and injectivity in G. |
| cellular_chain, universal_boundary | The integral coboundary kills gradients, and no nonzero finite chain on the universal cover annihilates its image. |
| vertical_injective | The t-edge equations force every finitely supported universal 2-cycle to vanish. |
| normal_limits | Normal chains have joint limit (0,1). |
| varying_targets | A single nested tower realizes the requested sequence of congruences. |
| compare_coefficients | Rank and prime-to-p torsion agree with the invariants over ℚ and ℤ[1/p]. |
| joint_limits | Both limits, both directions, the prescribed towers and eventual absence of fixed cosets, with the original coefficient rings. |
| simultaneous_prescription | Exact joint spectrum over all descending open chains and the non-normal realization. |

### Proof and correspondence with §4

* Factors, Detector, Gruenberg, Fraction, Affine, Residual and Aspherical
  give direct proofs of residual p and the cellular criterion for asphericity.
  A nontrivial reduced word is detected by adding a coordinate at each
  letter, activated on a state reached by its tail and no proper suffix.
  All permutations have p-power orders. At a single factor, the affine
  actions x ↦ translation by 1, t ↦ multiplication by A modulo p^n
  detect the infinite cyclic base. The stable letter is detected by height.
* Incidence, Cells, Coordinates, Propagate, CoordinatesMod and Diagonal
  compute the integral cokernel. Each orbit gives one cyclic summand of
  modulus A^(p^k) − 1, with modulus zero meaning ℤ. Here p^k is the index
  of the stable height of the point stabilizer. Ranks, Torsion and TopDegree
  compute the rank and prime-to-p torsion by direct product and CRT.
* Lift, Precision, Generate, Finite and Limits use the exact finite units
  (A^(p^k) − 1)/p^(k+c) where c = 2 for odd p and c = 4 at two.
  At precision p^n the same powers work for the two adjacent levels k,k+1
  whenever k ≥ n. This dispenses with passage to the limiting units in
  the construction. Units also proves the density assertion for the limits.
* Projection through Refine construct cyclic covers by explicit cocycles
  on the fibres of a finite normal quotient. The free product property
  extends the factor actions. A chosen orbit has one lift and its level
  increases by one. An unchosen orbit has p lifts and unchanged level.
  The stabilizer is open in the pro-p topology and cannot be normal.
* Depth through Tower give normal refinements cofinal among all p-group
  quotients, forcing the needed lower bounds by independent stable heights.
  Completion, Neighbourhoods and Lifting transfer the construction to G
  and prove the converse for arbitrary descending chains by compactness.
* Coefficient, WedgeChange and Retained identify localization of the
  cohomology by clearing denominators in both cochain degrees.
  LocalizedResult and JointLimits use the actual top-degree
  quotient over each coefficient ring. A nonidentity element eventually
  lies outside the containing normal subgroup and hence fixes no coset.

## Scope of verification

The formalization starts with cellular incidence data. The construction
of this data from a CW complex, the identification with singular cohomology
and the passage from a presentation to its presentation complex are
external. For Theorem 2 the coefficient at the universal t-edge from
x t⁻¹y is the difference of the coefficients of the cells y and x^A y.
UniversalBoundary computes this by pairing with the edge cochain at
that vertex. Vertical injectivity detects every nonzero finite 2-chain. The implication
from this criterion to contractibility of the simply connected cover
by Hurewicz and Whitehead is external.

For Theorem 1 the existence of an open uniform subgroup of a compact
p-adic analytic group, and the lower p-series facts stated in §2, are
external. The filtration hypotheses state exactly what is used. Sharpness
is checked on the cyclic cellular models. Geometric realization by maps
of spheres and the correspondence of those CW models with the cellular
data are external. In §3 disjoint transitive actions are the definition
of the input. The abstract classification of discrete actions by such
families is not a separate Lean target.

## Local verification

From this directory with elan installed:

    lake exe cache get
    lake build
    lake env lean CheckAxioms.lean

Challenge contains only the 34 expected theorem placeholders. The audit
checks all local proof declarations against propext, Classical.choice and
Quot.sound. Comparator runs separately on Linux. See the parent repository
for the submission workflow. The development was written and checked by
Codex under Luca Blanchi's direction.
