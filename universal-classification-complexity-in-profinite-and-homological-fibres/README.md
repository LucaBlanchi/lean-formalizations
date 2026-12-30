# Universal Classification Complexity in Profinite and Homological Fibres

Lean 4 proofs for [the preprint](https://hexagonmath.org/abs/2612.09651v1).
The manuscript and provenance are in [paper/main.tex](paper/main.tex)
and [paper/snapshot.json](paper/snapshot.json). The independent specifications
are in [Challenge.lean](Challenge.lean). [Solution.lean](Solution.lean) exports
the proved targets in the namespace `ProfiniteFibres`.

## Main results

**Theorem A.** The proof constructs a universal computably enumerable
equivalence relation E on the natural numbers. Every c.e. equivalence relation
reduces to E by a primitive recursive function. A primitive recursive list of
finite presentations describes groups ℤ⁴ ⋊ Fₘ of one fixed free rank, with two
area-preserving integral blocks. The groups are torsion-free and residually
finite, with isomorphic profinite completions. Isomorphism and abstract
commensurability both coincide with E. The proof includes an embedding in
SL₇(ℤ).

**Theorem B, group assertion.** The same actions work after pullback from
the free group to a closed surface group. A presentation by two copies of a
surface with one boundary component specifies both the group and the
handlebody projection. There is a fixed index whose equivalence class is
undecidable.

**Dilated families.** For any finitely presented, torsion-free, residually
finite K and any action of T = ℤ² on K, the construction gives a family of
split extensions with retractions to Δ = K ⋊ T. It retains universal
classification, computable presentations and the common profinite genus.
Every finite-index subgroup is directly indecomposable and has one end.
The proof gives a common matching of Farber towers. In the surface case,
each cover has an integral two-cycle of positive real simplicial seminorm.
Cyclic inverse images from Δ exhibit classes of order exactly pᵏ in
degree four for every prime p outside 2, 3, 5 and 7 and every positive k.

**Comparisons.** The bounded bar complex has explicit contractive comparison
maps, relative primitives and transfer formulas. When the first torus
direction acts trivially on K, each finite diagram also admits common
quotients comparing integral homology, ordinary cohomology and real
simplicial seminorms. One can specify a finite list of local systems
finitely generated as abelian groups, allowing infinite monodromy. The
quotients can be chosen simultaneously for all degrees. See
[the statement map and proof guide](COVERAGE.md) for the quantifiers,
chain models and the remaining parts of the paper.

## Scope

The results include the algebraic and computability content of A and B.
The manifold assertions and finite classifying spaces are open here.
The dilated construction uses free sources as in D, also when a prescribed
group K is included. This leaves an auxiliary free factor in the projected
base. The homology comparisons with that base do **not** give the prescribed
homology of Δ in E and F. The proof does not give the nilpotent construction
of C, the acyclic sources of E and F, or the final amalgam in G. The
finite-diagram comparisons do not supply a coherent integral equivalence
on the entire infinite diagram.

## Local verification

From this directory, with the pinned Mathlib dependencies available, run

```sh
lake build
lake env lean CheckAxioms.lean
```

Only the independent Challenge statements use proof placeholders.
CheckAxioms audits all declarations of Proofs and Solution. On a suitable
Linux host run the template comparison with `bash compare.sh`.
Local Lean checks do not imply a Palomar registration.
