# Universal Classification Complexity in Profinite and Homological Fibres

Lean 4 proof of the word-problem form of Theorem A in
[the preprint](https://hexagonmath.org/abs/2612.09651v1).
The manuscript and provenance are in [paper/main.tex](paper/main.tex)
and [paper/snapshot.json](paper/snapshot.json).

## Statement

Fix **any** finite presentation D. There is a fixed free rank m and, for
each word w, a group G(w) of the form ℤ⁴ ⋊ Fₘ. The groups are torsion-free,
finitely presented and residually finite. They all have isomorphic profinite
completions. Each of the following is equivalent to equality of w and v in D.

* G(w) and G(v) are isomorphic.
* They have isomorphic finite-index subgroups.

The monodromy is block diagonal with two determinant-one integral blocks.
For each fixed generator of Fₘ and basis vector of ℤ⁴, its image is primitive
recursive in the input word. No solution to the word problem is required.

The paper fixes a universal computably enumerable word problem at the outset.
The formalization quantifies over all finite presentations. Instantiating it
with such a universal presentation invokes the external existence result of
Miller and Nies–Sorbi cited in §1. We do not prove that existence result, or
an encoding of general finite presentations by natural numbers. The geometric
comments after Theorem A and Theorems B–G are outside the scope.

## Reading the statements

[Challenge.lean](Challenge.lean) gives independent specifications in the
namespace ProfiniteFibres. [Solution.lean](Solution.lean) exports three targets.

1. **invisible_overgroup** embeds any finitely presented group in a finitely
   presented group with no nontrivial finite quotients and with an element
   distinct from its inverse. See Amalgam through Overgroup. Amalgamating
   copies of Higman's group along infinite cyclic subgroups of D × ℤ
   gives a direct proof of the input needed from §2.
2. **rigid_action** constructs an integral representation of each free group
   of finite rank at least three. A nonzero integral intertwiner between
   two pullbacks with finite-index images forces the two maps to be inner
   conjugates. See Rational, Projective and Line through Realize. This is
   the consequence of §3 used here. We work over ℚ, using a slightly
   different spacing of the marks. Descent on denominators gives the
   rational fixed points. We do not claim a formalization of the stronger
   statements for real commensurators or absolute irreducibility.
3. **encode_words** is the main reduction. Base Y is the free product
   of two copies of the free group on a finite alphabet Y. The theorem
   supplies its isomorphism to a free group on Fin m. Plane and RankFour
   use multiplicative notation for the additive integer lattices.
   Special is preservation of signed area. FiniteRecipe gives the two
   block formulas on the two free factors. Classifies uses Mathlib's
   profinite completion in the category of profinite groups and
   AbstractComm uses arbitrary finite-index subgroups on both sides.
   FreeGroup.mk accepts arbitrary signed words, including unreduced words.
   Code represents four integers by differences of naturals. The final
   Primrec clause gives the coordinates at every fixed base element and
   every fixed lattice vector, so it applies in particular to the finite
   list of matrix entries specifying the actions.

The comparison uses twisted fibre products (Twist through Recognition),
limits of approximate isomorphisms (Align through Completion), and the
intrinsic abelian radical of finite-index subgroups (Radical through
Compare, FreeBase). The limit construction uses an ultrafilter to produce
actual inverse continuous maps. Classification through Algorithm assembles
the construction and proves primitive recursiveness using two folds on
signed letters. A fixed finite presentation is a parameter throughout,
not an input to a uniform algorithm for choosing generators in an
unspecified overgroup.

## Local verification

From this directory run

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Only the independent Challenge statements use proof placeholders.
CheckAxioms audits all declarations of Proofs and Solution. On a suitable
Linux host run the template comparison with `bash compare.sh`.
Local Lean checks do not imply a Palomar registration.
