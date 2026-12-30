# Statement map and proof guide

The target names below belong to `ProfiniteFibres`. Module names refer to
the [Proofs](Proofs) directory. Each target has its own independent signature
in [Challenge.lean](Challenge.lean).

## Universal inputs and Theorem A

* **all_word_problems** realizes every c.e. equivalence relation by equality
  of words in a finitely presented group. The presentation may depend on
  the relation. The words are a primitive recursive function of the input.
* **theorem_A** constructs a universal relation, a word model and a family
  with fixed free base. The code for a vector is a tuple of differences
  of naturals. `Matrices` supplies a primitive recursive evaluator at every
  fixed base element and lattice vector. In particular this covers the
  finite matrix entries at a basis. `Printed` gives a primitive recursive
  function returning lists of signed relator words on one finite alphabet.
  Each presented group is proved isomorphic to the desired extension.
* **affine_embedding** embeds the groups in SL₇(ℤ). PlaneRep, FourRep
  and SevenRep combine the two integral blocks and translation column
  with a faithful two-dimensional block for the free group.

UniversalCE and CompleteCE build a c.e. equivalence by mutual reachability
within each program's graph. Finite paths have bounded computations as
certificates. For a program enumerating an equivalence relation, one edge
suffices for each positive instance and paths cannot introduce false
positives.

Registers through Compiler implement primitive recursion by a finite
system of affine maps between sublattices of finite-rank free abelian
groups. The natural number k is stored as 2ᵏ. Iteration uses a counter with
a doubling step. The extension of predicates across the wires controls
backwards moves as well as forwards moves. Acceptor uses this construction
for the bounded computation predicate. The component of a distinguished
seed meets the output axes precisely at the accepted pairs.

GateOrbit, GateMove and Gate turn agreement of subgroup preimages into
permutations intertwining two embeddings. Track, TrackMap and Barrier use
shifted free generators as markers. The relations in RegistersLaw through
RegistersSound propagate centralization of a seed along the wires. A
decorated marker then forces equality of the conjugate codes at equivalent
inputs. For inequivalent inputs the characteristic function of one class
gives a distinguishing permutation model. Finitely, RegistersFP and
WordModel reduce the constraints to finite relator sets. This proves the
universal word-problem input internally. No hypothesis about the existence
of a universal finitely presented group is needed.

## Group reduction and Theorem B

* **invisible_overgroup** embeds a finitely presented group in a finitely
  presented group with no nontrivial finite quotients and with a marker
  distinct from its inverse. Amalgam through Overgroup use copies of a
  Higman group amalgamated along infinite cyclic subgroups of a product
  with ℤ.
* **rigid_action** gives the integral intertwiner rigidity required at
  finite index. Rational, Projective and Line through Realize work over
  ℚ with a modified spacing of marks and descent on denominators.
  Stronger statements about real commensurators and absolute irreducibility
  are outside this target.
* **encode_words** applies this to any fixed finite presentation.
  Twist through Recognition implement the twisted fibre products.
  Align through Completion take an ultrafilter limit of approximate
  comparisons in finite probes, with actual inverse continuous maps.
  Radical through Compare isolate the abelian normal subgroup at finite
  index. FreeBase through Algorithm assemble the classification and the
  word evaluator. Printed and RelatorLists give the additional presentation
  output in A.
* **theorem_B_groups** supplies the free and surface families together,
  including the undecidable class. If the enumeration of handles has
  length r, each piece is free on 2r letters and the double has the single
  relator equating the two products of commutators. This presents a surface
  of genus 2r after reversing one orientation. On each side the projection
  kills the second letter of every pair. The fixed-member assertion is
  undecidability for the indices of these explicit groups.

Reduction, Sandwich, DoubleNormal, Separating, Polygon and SurfaceBase
separate nontrivial elements using folds with long boundary conjugations.
The same folds control torsion and abelian normal subgroups. Slide and
Handlebody lift partial conjugation to the double by changing one handle
and conjugating the other side. LiftedCompletion and LiftedRecognition
transfer the finite-probe comparison and recognition. FixedMember uses
the equivalence relation identifying all halting inputs in a single class.

This model does not build a torus bundle, a classifying space or a
symplectic form. It proves no equivalence between diffeomorphism and
fundamental-group isomorphism. The abstract integral homology comparison
for A and B via Serre goodness in §4 is also outside the statement.

## Dilations, towers and geometry of ends

* **dilated_retracts** gives the explicit construction in the free-source
  case. Write A for ℤ[1/210]⁴ and T for ℤ². The first direction doubles
  A and the second acts by 105. The group is A ⋊ P where
  P = (F ∗ K) ⋊ T, T fixes F and acts on K by the prescribed action.
  The retract P → Δ kills F. The action on A is a scalar times the
  integral action from F. The model of A is specified by a torsion-free
  abelian group, an embedded ℤ⁴, clearing powers of 210 and surjectivity
  of the 210th power map. Localized through Scale construct it and its
  universal lifting operations. ScaledDescent through ScaledPrint give
  finite presentations by adjoining the root relations.
* **farber_towers** keeps one descending tower per member. Each begins
  at the full group. Every nonidentity element eventually fixes no coset.
  The same profinite isomorphism for a pair matches the tower, all the
  split levels and their intersections with pullbacks of finite-index
  subgroups of Δ. It also supplies approximations on any finite diagram.
  A cover is matched by membership in the closure of its canonical image
  under the Mathlib profinite completion map.
* **one_ended_covers** applies to all of the rank-four extensions and to
  every finite-index subgroup. The formulation uses the standard cut
  criterion for one end of an infinite finitely generated group.
  A subset with finite symmetric difference under each right translation
  is finite or cofinite. EndTail and EndGrid compare eventual values on
  two independent lattice rays. A pair of exceptional edges determines
  at most one point of disagreement. Normality makes the common eventual
  value invariant under the entire group.

Denominators, IntegralIntertwiner, ScaledAction, Intrinsic and
ScaledComparison clear denominators and separate the scalar contribution
to a finite-index intertwiner. Independence through RegularIndependent
use a free group on translates indexed by K to handle free products.
CrossFactors, Nonscalar and ScaledIndecomposable control commuting
factors in each finite cover.

LateShift through InvisibleShift enlarge the free source by dummy letters
and an anchor. Substituting long conjugates for the dummy letters kills
the chosen shifted words and eventually preserves each prescribed
nonidentity word. Congruent through BaseTower arrange compatibility with
earlier finite quotients. FibreTower and Slice add characteristic lattice
levels. JointAlignment through TowerFamily take a joint ultrafilter limit.
The dummy letters remain free in the discrete group. This argument uses
finite approximations and does not construct an integral conjugator
acting on every representation at once.

## Bounded comparisons, seminorms and chains

* **abelian_inflation** treats any epimorphism with abelian kernel.
  FinitelyAveraged and InvariantMean construct an invariant mean by
  telescoping over finite boxes and taking an ultralimit. Bar through
  Inflation average each slot of the homogeneous bar complex. An explicit
  prism gives a homotopy with degree-dependent norm bound. Pullback
  preserves cup products, commutes with the finite trace formula and
  preserves each uniform bound. Cone and Relative compare relative cones
  for arbitrary families of pulled-back subgroups. The bounds apply before
  quotienting by the zero seminorm.
* **bounded_diagrams** constructs a common quotient for each finite list
  of covers. Each arrow to the quotient has abelian kernel and the covers
  are actual inverse images. **compared_families** includes this conclusion
  for the free and surface families.
* **chain_diagrams** gives one bijection for all covers in a finite
  diagram of the dilated groups. It preserves the sets of evaluations of
  finite real chains on homogeneous quasimorphisms for every defect bound.
  The definition of scl uses the dual defect-one supremum divided by two.
  The result includes nullity against characters. Quasimorphism through
  ChainDiagrams use powers and dilation to force constancy on the relevant
  fibres. Generalized Bavard duality with the surface definition is not
  reproved.
* **split_comparisons** works on the split levels without a finiteness
  condition on the family. The maps in both directions discard the
  abelian coordinate. Composites are idempotents with abelian kernel.
  SectionPrimitive through Sections give uniform primitives for the
  difference from the identity on the relative cones, including cones
  built from the actual subgroup cochains. Transversal and ProductTransfer
  use product coset representatives to compute the transfer factor.
* **positive_surface_covers** supplies a positive integral two-cycle
  on every finite cover in a surface specialization of D. CircularLine
  through Height use an ordered lift of the rational projective line.
  The height has defect at most one. A product of commutators realizes a
  nonzero central deck translation. Origin and FiniteRestriction turn the
  resulting cocycle into a class surviving restriction and pullback along
  a retract. Pairing obtains a cycle and a positive lower bound for the
  mass of every representative after adding a real boundary.
* **abelian_seminorm** identifies the full real simplicial seminorm
  under projection by an abelian kernel. Mass through Seminorm use
  Hahn–Banach to represent lower bounds on the mass of a cycle modulo
  boundaries by cocycles bounded by one.

## Ordinary and local coefficients

* **scalar_homology** compares every finite cover with its image in P
  whenever P has a central doubling direction w. It gives rational and
  real homology and cohomology and preservation of the simplicial seminorm.
  If the projected subgroup contains w it also gives integral homology
  and ordinary cohomology with arbitrary trivial abelian coefficients.
* **projected_families** puts these results, the towers, the split
  retractions and the universal relation together. Central doubling is
  obtained when the first torus direction acts trivially on K. It also
  gives the degree-four torsion conclusion below, including for nontrivial
  torus actions. The surface specialization additionally has positivity.
* **integral_diagrams** works with any finite diagram on the target
  side of a fixed matching satisfying `Tower.Approximates`, when the
  common base has a central doubling direction. **local_diagrams** adds
  arbitrary finitely generated abelian local systems on those covers.
  Repetitions in the list are allowed. The extra fixed-lift condition is
  proved in `Tower.strong` and included in `ProjectedFamilies` under the
  same centrality condition. Both results apply in `Euler.DSpecial`.
* **local_products** detects exactly which biadditive coefficient maps
  are equivariant after pullback by a surjection. It proves naturality of
  the Alexander–Whitney product on homogeneous cochains. It takes
  cocycles to cocycles and a pair with a boundary factor to a boundary.

Here is the algebra of the comparison. Two common quotients D and E
come with a map u from E onto D. The two covers in a matched pair sit
over the same subgroup V of D and over its inverse image in E.
Monodromy factors through V, and this action is pulled back on both
sides. On cohomology, inflation from V is onto and has kernel exactly
the kernel of inflation along the restriction of u. On homology the
arrows into V are injective with image exactly that of the restricted u.
These statements use cycles and existence of primitives or bounding
chains. The maps are induced by actual group homomorphisms. The common
quotients work for all degrees simultaneously. The same choice includes
the constant-coefficient comparisons, real seminorms, bounded comparisons
and the bijection preserving the evaluation sets.

The homogeneous complex stores all degrees on lists. A degree-n cochain
is supported on lists of length n+1. The differential deletes entries
with alternating signs. In the twisted model `Reg p ρ` imposes equivariance
through the map p and the action ρ. Integral chains are finitely supported
functions. The normalized representative translates the first vertex to
the identity. For local coefficients the same translation acts on the
coefficient. The proofs include the identities for projection, boundary
and pushforward. Characters into ℚ/ℤ detect boundaries and give the passage
between cochains and chains.

The following proofs explain the quantifiers in these statements.

1. Prisms through ProjectionPower compute the action of mth powers in
   cohomology of a free lattice, by separating off a cyclic coordinate.
   The two obstructions to a primitive are restriction to the remaining
   lattice and an edge one degree lower. Taking a discrete antiderivative
   makes the corrected primitive invariant. Equations through LatticePower
   clear a common denominator for each finite set and solve the resulting
   equations. DualEquations includes character groups by treating
   additivity as part of the linear system.
2. Double through OrdinaryComparison use a total complex of homogeneous
   cochains with two lists of variables. In each positive fibre degree
   the horizontal prism compares dilation to the identity. Above degree
   four the fibre contribution vanishes. At the doubling direction the
   four scalars 2ⁱ−1 divide 210. This permits division on the localized
   fibre. CoefficientLift through AllCoefficients pass from injective
   targets to general trivial coefficients by an exact sequence.
3. Refine through Rung replace division by passage to a deeper lattice
   level. Pullback to the new kernel factors through a power map via
   unique roots. LevelRoot through Stable choose a succession of levels
   to remove all four positive fibre degrees and the remaining edge
   obstruction. Repeating the construction compares both images and
   kernels. Fine and QuotientLevels choose a single base automorphism
   whose multiplication errors disappear at the deepest level.
4. TwistAction through TwistChase extend the double-complex argument to
   nontrivial monodromy. TwistPolynomial through TwistCokernel obtain
   integer annihilators using a noetherian module of endomorphism codes.
   TwistFinite uses congruences modulo powers of two and a separate test
   for torsion to make the action of a deep lattice trivial.
   TwistPeriod through TwistDiagram choose levels before the discrete
   approximation and show they still work on the matched cover.
   CoeffDual through CoeffPlan treat the contragredient character module.
   CoeffProduct and CoeffProducts prove the Leibniz and pairing statements.

## Section 15 and the remaining scope

Cube through CubeModel prove the assertion `CyclicTorsion` included in
**projected_families**. The kernel of a character of Δ into the units
modulo pᵏ defines a finite cyclic quotient. Its inverse image has an
integral class of order exactly pᵏ in degree four with zero pushforward.
Four successive lattice prisms give a cycle. The product of the two area
forms evaluates to four modulo pᵏ. A power of doubling acting by inner
conjugation gives a nonzero annihilator. Taking a suitable multiple of
the original class gives exact order. This calculation uses the two
special integral blocks in rank four. It does not assert the general
exterior-power test or the acyclic-source construction.

**homology_obstruction** proves the general limitation at the end of §15
about injectivity of integral H₁. In a residually finite group, any
nonidentity kernel element survives in a finite group. Pulling back its
cyclic subgroup gives a cover where an explicit one-cycle in the kernel
is detected by a character.

The work leaves open the nilpotent construction of C and its comparison
on the entire diagram, finite classifying spaces and their dimension
bounds, the prescribed homology and small-index conditions of E and F,
and the acyclic kernel and amalgam of G. In particular, P still contains
the auxiliary free source. There is no claim of an exact tensor
equivalence of the entire category of local systems or natural zigzags
of differential graded algebras for the infinite diagram. Discrete
approximations chosen for different finite diagrams can differ.
The obstruction in §17 is also outside the formalization.
