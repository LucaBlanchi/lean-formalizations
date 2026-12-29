# Prescribing a Fox derivative

[Hexagon 2612.03372v1](https://hexagonmath.org/abs/2612.03372v1)

This project verifies the group-theoretic construction in §3 of Luca Blanchi,
*Realization of L²-Torsion Polytopes in Low Dimensions*, and the group-ring
observation in §4. See [the manuscript](paper/main.tex) and
[its provenance](paper/snapshot.json).

## Statements

The four comparison targets in [Solution.lean](Solution.lean) belong to
`FoxPolytopes`. The definitions are visible alongside the corresponding
statements in [Challenge.lean](Challenge.lean).

* **prescribe_support** starts with a finite type ι of size n−1. The group A
  has generators a, b and xᵢ with a²=b³ and xᵢa²=a²xᵢ. Its abelianization
  is the integer lattice indexed by Option ι. For any finite set V of at
  least two lattice points, a word r in A ∗ ⟨y⟩ has all the properties
  collected in `Good`, detailed below.
* **general_support** proves the same construction for any A whose
  abelianization is torsion-free and whose commutator subgroup contains
  an infinite order element. The abelianization is specified by its
  universal property and surjectivity.
* **presentation_bound** gives an explicit isomorphism class of presentations
  of the resulting quotient with n+2 generators and at most n+1 relations.
* **handle_coefficient** gives an augmentation-one element with any
  nonempty finite prescribed support along a surjection to an abelian group.
  This includes singleton sets, treated by a single group element.
  In §3 of the paper a point needs no extra cell pair.

## What is proved

1. The relator is a product of conjugates of y and its inverse. Its exponent
   sum is one and it is not a proper power or conjugate into a factor.
   A embeds by a split inclusion into G = (A ∗ ⟨y⟩)/⟨⟨r⟩⟩. The retraction
   followed by the coordinate map exhibits the abelianization of G.
2. A conjugate has a cyclically reduced syllable list of length at least 30.
   Consider cyclic permutations in either orientation, with an optional
   split of the first syllable across the ends. If a candidate piece
   with its last syllable removed is a prefix of two distinct such lists,
   it has length at most three before removal and thus strictly less than
   one sixth the length of either list. This includes weak reductions where
   the final syllable merges. The standard free-product conjugacy theorem
   relating this list description to all weak cyclic conjugates is external.
3. For the quotient map ρ there exists a crossed derivative d on A ∗ ⟨y⟩
   with values in ℤ[G], zero on A, equal to one on y, and satisfying
   d(uv) = d(u) + ρ(u)d(v). For every such derivative, d(r) has augmentation
   one. The image of its support in the lattice is exactly V, as is the
   support after applying the group-ring homomorphism to the lattice.
   These are separate equalities, ruling out both kinds of cancellation.

The proof uses finite avoidance to choose lifts in place of Bass–Serre
length estimates. The commutator acts by a nonzero translation on the
integer plane in an auxiliary affine representation. The construction of
the derivative uses a semidirect product. Applying the derivative to a
hypothetical conjugate of y also rules out conjugacy into its factor.

The geometric applications remain outside this development. In particular
there is no formal proof here of local indicability, cubulation, the cellular
interpretation, the L²-acyclicity or torsion calculation, or the handle and
doubling arguments for Theorem 1.

## Reproduction

From this directory with elan installed, run

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Only Challenge contains the deliberate placeholders used for comparison.
The audit checks all declarations in Proofs and Solution, allowing only
propext, Classical.choice and Quot.sound. The comparator configuration
is [comparator.json](comparator.json). Local compilation and axiom checks
are separate from external certification.
