# A Short Proof of Mnëv's Universal Partition Theorem

[Hexagon 2612.07349v2](https://hexagonmath.org/abs/2612.07349v2) ·
[Manuscript](paper/main.tex) · [Snapshot provenance](paper/snapshot.json) ·
[Statements](Challenge.lean) · [Solution](Solution.lean) · [Proof modules](Proofs)

## Theorem 1

**Mnev.universal_partition** covers arbitrary finite families of multivariate
integer polynomials, including empty sets of variables or equations. The
label set, positive basis, designated triples, readout and orientation
tables are chosen once for all sign vectors. The following conclusions
use these same data.

* **Partition** gives disjoint ordered triples, the prescribed signs and
  constancy on every other triple up to permutation. The rational readout
  has nonzero denominators even on zero sets. Each restriction to at most
  six labels has a planar realization, including for impossible sign vectors.
* **SimpleAcyclic** states nontriviality, alternation and the full six-label
  exchange implication for rank-three chirotopes. Every distinct pair extends
  to a basis. For every positive basis and every label at least one of the
  three single substitutions has positive sign. This is acyclicity in
  fundamental circuit form. The three substitution minors are the Cramer
  coefficients up to a common positive factor. A positive circuit would
  give a label with all three coefficients nonpositive after extending the
  remaining independent labels to a basis. The proof in
  [Chirotope](Proofs/Chirotope.lean) derives these sign conditions from
  planar determinants on at most six labels.
* **Feasible** gives both directions of ordinary planar realizability
  without fixing a frame. [Unnormalized](Proofs/Unnormalized.lean) moves
  a positive basis to the specified triangle by an affine map. In particular
  an empty sign condition gives a nonrealizable chirotope.
* **Stable** records the interval fibres and rational charts on a common
  set of witnesses. **StableEquivalence** gives a homeomorphism of the
  actual unions, rational in both directions and matching every stratum.
  [Projection](Proofs/Projection.lean) clears denominators with positive
  factors and proves that adjoining one scalar imposes exactly a finite
  system of strict affine inequalities with integer polynomial coefficients
  in the old coordinates. Every allowed value extends to a witness.
  [Homeomorphism](Proofs/Homeomorphism.lean) descends to the coordinate
  images and proves continuity of the inverse maps.
* **Nash** supplies one analytic embedding of the whole product with a
  finite real coordinate space. Its Fréchet derivative is injective at
  every point. The graph is semialgebraic, using finite intersections and
  unions of polynomial sign tests. Every inverse coordinate is a polynomial
  fraction with positive denominator on the image. Over each sign stratum
  the image is exactly the corresponding normalized realization space.

## Circuit size and orientation tables

The final paragraph of the paper discusses circuits. **StraightLine**
retains the input variables and all intermediate integer polynomials.
Addition, subtraction and multiplication each cost one, regardless of reuse.
An integer literal costs the binary length of its magnitude plus one.
Write n for the number of inputs, m for the number of outputs and ℓ for
the resulting cost, excluding these two lists. **Computes** permits repeated
outputs. Lean proves every family has such a description.

[Size](Proofs/Size.lean) uses at most two new positive wires per addition
or subtraction, six per product and four per bit by binary doubling.
The initial bank has two wires per variable and constants 2 and 3.
Adding at most m output sums gives w ≤ 2n + 2 + 6ℓ + m wires.
[Instructions](Proofs/Instructions.lean) assigns five rules to each
of 1 + 2w + m blocks. Unused slots repeat a valid instruction.
Each block also has five base marks. Each rule and each comparison has
four auxiliary labels. Two more labels complete the frame. Thus
[Quantitative](Proofs/Quantitative.lean) counts exactly 27 + 50w + 29m
labels. **SizeBound** holds simultaneously for every description of
the same family, by choosing a least cost for the existence proof.

* The number of labels is at most B = 127 + 100n + 79m + 300ℓ.
* The ordered table for one sign vector has at most B³ entries.
* Every zero-based label index takes at most 9 + size(n + m + ℓ + 1)
  bits, where size is binary length.

**Encoded** provides one common record per label. All positions, levels
and sign indices fit in the label index bound. The executable
[Table.lookup](Proofs/Table.lean) reads three records, branches on their
types, levels and directions, and consults at most one prescribed sign.
[Directions](Proofs/Directions.lean), [Records](Proofs/Records.lean) and
[BlockData](Proofs/BlockData.lean) prove the formulas. [Encoding](Proofs/Encoding.lean)
and [Numbering](Proofs/Numbering.lean) identify the output with every
entry of the theorem's tables, including the unrealizable cases.

With the records supplied, filling the table takes one bounded lookup per
ordered triple. The formal bounds count labels, entries and index bits.
The formalization does not give a machine-cost semantics or a timed
implementation of the circuit-to-record compiler. In particular it makes
no efficiency claim for the classical choice of a least-cost description.

## Section 2

**Mnev.extra_collinearity** computes the determinant for arbitrary anchor
scale and its three evaluations along the line of constant input differences.
For nonzero scale and 0 < g < h, [Collinearity](Proofs/Collinearity.lean)
characterizes all homogeneous solutions to the two intersection problems,
identifies the base crossing and proves the collinearity criterion under
every invertible linear change of homogeneous coordinates. Matching the
named points to the historical drawings remains a reading of those sources.

## Additional proof map and differences

Circuit compiles pairs of positive wires. Layout, Print and Evaluate locate
them on an ordered base. Program encodes equations and comparisons via
four-point gadgets. Separate and Assembly prove geometric separation.
Local and Rank give the small restrictions even when the prescribed signs
are inconsistent. Normalize, Recover and Inverse force every realization
back into the same layout. Partition assembles the orientation conclusions.

There are more free base translations than in the paper. Offsets and
Variables give their exact fibres. The placement of a gadget first
chooses the ratio of anchor separation to height, then the height.
Profile, Linear, Extend and Tower prove both directions of the affine
inequalities and the ability to complete every admissible prefix.
Bridge and Stable identify the global rational charts.

Interval proves that the logarithmic-derivative coordinate from the paper
maps each open fibre bijectively to the real line. Implicit proves joint
analyticity by applying the analytic inverse function theorem to a triangular
map. Rectify iterates this argument. Semialgebraic and Nash give the inverse,
graph and embedding claims.

## Local checks

With the pinned Lean and Mathlib versions, run

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Only the two Challenge placeholders are intentional. The solution imports
no challenge declarations. The audit checks every declaration in Proofs
and Solution for dependence on axioms other than propext, Classical.choice
or Quot.sound. Comparator and registry review are separate. No human
mathematical review is claimed.
