# Realization and Integrality of p-Adic Betti Numbers

A Lean 4 formalization of Theorem 1 for the compact two-dimensional
affine target and the one-relator embedding and prescription assertions
of Theorem 2 in [the preprint](https://hexagonmath.org/abs/2612.03370v3).
The local text is in [paper/main.tex](paper/main.tex). Its source revision
and checksum are in [paper/snapshot.json](paper/snapshot.json).

## Main results

For every prime p, a single finite C′(1/6) presentation realizes every
common p-adic first Betti number by varying a dense homomorphism to a
single torsion-free compact group on ℤₚ². The same presentation and
target realize any specified set of integral characteristics, with
algebraic independence on its complement. The limits hold along every
decreasing open normal chain with trivial intersection. The proof
uses no approximation theorem as a hypothesis.

The first Betti number is the dimension of additive characters into the
coefficient field, i.e. first cohomology with trivial coefficients. The
subgroups are the actual preimages in a Mathlib PresentedGroup. The
finite dimension calculation uses a stabilized Shapiro isomorphism.
The theorem proves the combinatorial small cancellation condition,
including the exclusion of proper powers. The external consequences
in geometric group theory (torsion-freeness of the source, asphericity,
hyperbolicity and virtual specialness) are outside the formalization.
The target is specified by its homeomorphic coordinates and group law,
with a separating open normal chain of exact p-power indices. Lean
checks its torsion-freeness and failure of virtual abelianness, without
using the terminology of analytic Lie groups.

For the embedding version use a different fixed presentation. Its group
is fully residually free. The first map still prescribes the values.
A second map to an open subgroup of SL₂(ℤₚ) makes the product map
injective, with dense image in the product. The proof checks compactness,
absence of torsion, and a separating filtration by open normal subgroups of
p-power index. The dimension five is encoded by two affine coordinates
and openness in SL₂(ℤₚ), without invoking a theorem about Lie dimension.
There are two constructions. The first uses several relators. The second
has a single defining word. In both, torsion-freeness of the source follows
from the proved injection into a torsion-free target. Hyperbolicity and a
finite two-dimensional classifying space are outside the formalization.

## Finite systems

Fix a prime p and put N = p^M. Work on functions of two coordinates in
ℤ/N, over any field of characteristic different from p. The two translations
in the systems are

    A f(x,y) = f(x, y + 1 + p²x)
    H f(x,y) = f(x + 1 + p²x, y).

They generate the right regular action for the group law
g·g′ = g + (1 + p²x)g′, where x is the first coordinate of g.
The geometric sum of the powers of 1+p² gives a permutation of ℤ/N
by lifting the exponent, also at p=2. This identifies the action with
the affine case D=1, s=2 in §§2–5, used at the start of §6.

The fixed list of equations uses A, H, marked powers of A, addition and
subtraction. The number of equations per block and the number of blocks
depend only on p. At level M a marked exponent is reduced modulo N. The
subspace of solutions of one block is specified by `Affine.valid`, with
no inverse or average in its definition. The rank theorem also proves that
these solutions form a subspace, so taking their span in `Affine.nullity`
preserves them. `Affine.total` adds the nullities of the blocks, including
the fixed bank of low-digit gates.

## Comparison targets

All eight names are in the namespace `PadicBetti`. Their independent
statements appear in [Challenge.lean](Challenge.lean).

| Target | Claim |
| --- | --- |
| `compression_tests` | On a nonzero selected vector, the two §3 comparisons are exactly the digit and divisibility tests. The order of the scalar is written p·q, so q plays the role of p^(s−1). |
| `increment_prescription` | For weights c·p^(b+Dk), D>0 and nonzero integer c, three marked p-adic units and one common offset prescribe the §5 arithmetic outcome. |
| `finite_nullity` | For each M≥4, the selected contributions are φ(p^n) for the passing levels n>4. The remaining dimensions count the cutoff and test variables. |
| `common_affine_tower` | The limit of 1 plus the total nullity can be any p-adic integer, simultaneously for all allowed fields. |
| `simultaneous_affine_tower` | A single choice of parameters gives integral shifted limits on a prescribed set of characteristics and algebraically independent shifted limits elsewhere. The integer can be specified in advance when the set is finite or contains zero. |
| `affine_betti_realization` | Both assertions of Theorem 1 for the two-dimensional affine model, with the source described by small cancellation. |
| `embedded_betti_realization` | Both prescriptions for a single fully residually free finitely presented source, with dense injections and a fixed product target. |
| `one_relator_realization` | Same two conclusions with a single defining relation, fixing the presentation and target before prescribing any values. |

In the two intermediate affine tower statements the leading 1 is the
Euler shift. Both realization theorems include its derivation. Arbitrary
non-virtually-abelian analytic targets in Theorem 1 remain open here.

## Proof map and differences

* `Compress`, `Scalars`, `Tests`, `Evaluate` derive the two comparisons.
  `Weyl` also gives concrete models satisfying the phase relations.
* `CRT` through `Program` construct compatible residues. For M the product
  of the selected primes, differences Mk and M(1+Mkj) have exactly the
  desired common prime divisors. `Taylor`, `Growth`, `Residues` and
  `Independence` use an integral Taylor remainder and congruences to obtain
  algebraic independence. `Labels`, `Affine`, `Prescribe`, `Interlace`
  and `Limit` implement the simultaneous schedule and the common value.
* `Orbit` and `Group` prove the finite group calculation. `Frequencies`
  through `Dimension` diagonalize the vertical translations on the full
  grid. In each fibre one uses the auxiliary rotation x ↦ x+1, which has
  the same average as H. `Base`, `Descent` and `BaseLimit` transfer the
  dimension from an algebraic closure using coordinate functionals.
* `Cycle`, `Step`, `Word`, `ProgramWire`, `Compiler` and `Split` linearize
  the comparisons. We impose x = (A^(p^4)−1)z with Hx=x. On this fixed
  space that single cutoff removes precisely the first four levels.
  For an inverse operation use output (A−1)u and impose
  (A−1)((A−1)²u−x)=0. This implements the inverse on the complementary
  space and sends the invariant component to zero. A projection uses
  output A^v x−(H−1)u and requires it to be H-fixed. Each operation has
  one wire and N free auxiliary dimensions. The cutoff has p^4·N free
  dimensions. This variant changes the finite auxiliary count in §3.1.
  All its auxiliary terms tend to zero p-adically.
* `Fixed`, `Gates`, `Count` and `Tower` finish the count. The p^4 gates
  impose H-invariance and invariance under either A or A^p. Keeping r
  gates of the latter type adds p^4+(p−1)r. This supplies every residue
  modulo p^4. The remaining digits come from the j-fold repetitions of
  the comparison for each j<p.
* `Shapiro`, `Cochain` and `Presentation` pass from systems to presentations
  directly in first cohomology. A difference of expressions becomes
  a product with an inverse. Translation becomes conjugation. With x
  unknowns killed and t translator generators marked, the first Betti
  number on a finite quotient Q equals 1 plus the nullity plus
  (t−1)|Q|. This transposes the organization of §4 and avoids the
  intermediate second Betti number.
* `Instructions`, `Blocks`, `DirectSum`, `Markings` and `Bank` compile
  the test equations to a single finite symbolic system. `Padding`,
  `Sixth` and `PaddedSystem` insert fresh letters before the core and
  their inverses after it in the same order. Their lifts commute in
  the additive fibre. A subword occupying at least a sixth of a
  relator sees a consecutive pair in one of these strips, determining
  orientation and position. This replaces the private commutators.
* `Target` and `TargetStructure` construct the compact affine group and
  its quotients. `UserGroup` realizes the rank formula on the coordinate
  quotients. `FibreSum`, `Period`, `Readout`, `Invisible`, `VisibleIndex`,
  `Bridge`, `Compare`, `AnyCover` and `Universal` prove independence of
  the chain directly. For a finite quotient between levels N and m,
  the vertical return time to the horizontal subgroup is p^k with
  m ≤ k ≤ N. Averaging over kernels identifies the projected solutions
  with those at level k. All auxiliary dimensions vanish modulo p^m.
  This argument uses only finite group actions and compactness.

## Embeddings with several relators

The extra construction follows the trivial-quotient idea in §7 and
avoids the Heisenberg compression and the representation variety.
The cost is one leaf group for every pair of a row and a translator.

* `Clear` and `ClearBank` eliminate the primary variable using the
  cutoff equation. Every row now has augmentation zero, and this
  substitution leaves the solution dimension unchanged.
* `Marker`, `Branch` and `Amalgam` attach a free group on four generators
  along the usual genus-two surface boundary. Its image in the central
  free group is [r,s][v,e[k,l]] where e is the word of the row and
  r,s,v,k,l are private letters. Only v has nontrivial marking among
  the new letters in the affine factor, and it is sent to the translator.
  The two-sheet permutation action detects the commutator [k,l].
* `Cancel` through `Discriminate` prove the large-powers argument
  directly. Each oriented loop is recognized by a single positive r
  and the sign of the next letter. Cancellation of two long powers
  forces them to be opposite orientations of the same loop and the
  intervening coefficient to be in its cyclic group. Reduced syllable
  forms exclude this case. Twisting each leaf by the same integer
  therefore separates every fixed nonidentity element for all
  sufficiently large positive integers. `Twist` passes to the compact
  closure of the simultaneous powers and uses Baire.
* `Torus`, `Route` and `DensePair` send each private leading pair to
  the same conjugate of u^m,v^m with a different conjugator per pair,
  where m is sufficiently large and prime to p. On the finite torus
  (ℤ/m)², the path to (j,j) followed by a horizontal or vertical turn
  around the torus and the return path records one distinct letter
  on a wrap edge. This proves freeness while keeping every leaf
  surjective on every congruence level.
* `Cone`, `Ping`, `Unipotent`, `MatrixTower`, `MatrixPower`, `Torsion`
  and `MatrixOpen` use the two elementary matrices with coefficient
  p². A signed cone argument gives freeness. The p-th power raises
  the first nonzero congruence level by one. Products of four
  elementary matrices cover the level-four congruence subgroup.
* `Fox` through `StarBetti` compute the rank for an arbitrary finite
  quotient H. The leaf equations span all differences along the image
  J of the second factor. Averaging over J reduces the remaining
  equations to the vanishing of every translated difference of each
  row on H/J. A constant row with zero average must vanish. This
  uses the restriction on the coefficient characteristic.
* `Projective`, `Faithful`, `JointQuotient`, `Mixed` and `Embedded`
  combine these facts with the affine rank comparison. The proof
  includes mixed finite quotients, so arbitrary open normal chains
  give the same answer.

## A single relation

The separate construction in [Proofs/Single](Proofs/Single) uses a cyclic
double. The two copies of a free group identify a word starting with a
commutator on private generators. One can give both copies the same
images modulo the auxiliary finite quotient. Twisting the second copy
by powers of the common word preserves those images. This lets the
proof use large powers and compactness instead of an argument on a
representation variety.

* `Compression.encoded` packs the affine system into one scalar
  equation using the finite Heisenberg group over ℤ/pˢ, with s = 2d+1.
  Orthogonal translates and projection differences supply a factor
  c = (p−1)pˢ and a choice of low digits.
* `Double`, `Embedding` and `Realize` prove discrimination by free groups
  and construct the injection. `LocalGroup` and `Specialize` give an open
  subgroup of SL₂ and its Heisenberg quotient.
* `Projection`, `Ledger`, `Cost` and `Exact` compute the Fox rank. The
  commutator terms generate the differences along the kernel of the
  finite projection. After reduction, the two halves contribute the
  same range. `Sequence` compares with arbitrary open normal chains.
* `Adjust` and `Scaled` solve the remaining congruence and rescale the
  characteristic-dependent increments. The additive shift is
  1 + (1 + (p−1)a) with 0 ≤ a < pˢ. `Together` and `Final` choose a
  single presentation before the low digits, the set S or the integer z.

## Reproduction

Run in this directory with the pinned toolchain and Mathlib revision.

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

The eight placeholders in Challenge are intentional. The solution imports
only the proof tree. The audit checks all declarations in Proofs and
Solution against propext, Classical.choice and Quot.sound. Comparator and
registry review are separate steps. No human mathematical review is claimed.
