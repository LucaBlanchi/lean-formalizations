# A Short Proof of Mnëv's Universal Partition Theorem

[Hexagon 2612.07349v2](https://hexagonmath.org/abs/2612.07349v2)

The two statements are in [Challenge.lean](Challenge.lean). The proofs are
in [Solution.lean](Solution.lean) and [Proofs](Proofs). The source is frozen
in [paper/main.tex](paper/main.tex), with provenance in paper/snapshot.json.

## Scope

**Mnev.universal_partition** proves Theorem 1 for arbitrary finite families
of multivariate integer polynomials, including empty sets of variables or
equations. It produces one set of labels and orientation tables for every
sign vector, including impossible ones. The same tables enter all three
parts of the conclusion.

* Partition records the positive basis, simplicity, local realizability,
  disjoint triples and constancy on all remaining triples. It also gives
  explicit rational decoding, with nonzero denominators even at zeros.
  LocalSix supplies a planar realization on any six or fewer labels.
  This geometric certificate implies the rank-three chirotope axioms,
  which test at most six labels. A circuit has size at most four, and
  extending an independent subset to a basis uses at most two further
  labels. Its planar restriction therefore certifies acyclicity. The Lean
  statements use the geometric conditions directly, without importing an
  axiomatic library of oriented matroids.
* Stable expresses simultaneous stable equivalence. A seed is a family
  of coordinate functions on the set of witnesses. Each step retains
  the old coordinates and adjoins one scalar. The allowed fibre is
  **exactly** a finite intersection of open half-lines. Implication in
  the reverse direction ensures each permitted value extends to a full
  witness. Coefficients are rational functions over the integers with no
  poles on the domain. Multiplication by squared denominators converts
  these inequalities to the polynomial convention. The final coordinates
  and planar points are rational in each other. Witnesses with identical
  recorded coordinates have no separate geometric meaning.
* Nash gives an analytic map from the whole product with a finite real
  coordinate space. It proves topological embedding, injective Fréchet
  derivative everywhere, semialgebraic graph, and a polynomial fraction
  with strictly positive denominator for every inverse coordinate.
  Semi uses finite unions and intersections of polynomial sign tests.
  The image over each sign stratum is precisely the corresponding
  normalized realization space.

**Mnev.extra_collinearity** computes the homogeneous determinant of
section 2 and its three evaluations for every choice of anchor scale.
The identification of labels in the cited historical drawings and the
construction running time discussed at the end of the paper are outside
the formalization.

## Proof map and differences

The proof compiles pairs of positive wires from integer polynomials
(Circuit), locates them on an ordered base (Layout, Print, Evaluate) and
encodes equations and comparisons via four-point gadgets (Program).
Separate and Assembly prove geometric separation. Local and Rank build
the tables, including the small restrictions of unrealizable sign
patterns. Normalize, Recover and Inverse force every realization back
into the same layout. Partition assembles the orientation conclusions.

There are more free base translations than in the paper. Offsets and
Variables give their exact fibres. The placement of a gadget first
chooses the ratio of anchor separation to anchor height, then the
height. Profile, Linear, Extend and Tower prove both directions of
the resulting affine inequalities and the ability to complete every
admissible prefix. Bridge and Stable identify the global rational charts.

Interval proves the logarithmic-derivative coordinate from the paper
maps each open fibre bijectively to the real line. Implicit proves
joint analyticity by applying the analytic inverse function theorem
to a triangular map. Rectify iterates this argument. Semialgebraic
and Nash recover the inverse and give the graph and embedding claims.

## Local checks

With the pinned Lean and Mathlib versions, run

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Only the two Challenge placeholders are intentional. The solution
imports no challenge declarations. The audit checks every declaration
in Proofs and Solution for dependence on axioms other than propext,
Classical.choice or Quot.sound. Comparator and registry review are
separate. No human mathematical review is claimed.
