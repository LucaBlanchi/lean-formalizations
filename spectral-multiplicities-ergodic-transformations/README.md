# Spectral Multiplicity Sets of Mixing Transformations

Selected results from [the paper](paper/main.tex), also available as
[Hexagon 2612.03847v4](https://hexagonmath.org/abs/2612.03847v4).
The nine comparison statements in [Challenge.lean](Challenge.lean) cover
the algebra of the multiplicity construction, quantitative estimates for the
transfer of models, and spectral separation under finite-vector approximation.
The two main existence theorems for transformations remain open in this
formalization.

## Orbit counts and ranks

* **universal_orbits** (§2). For each positive base rank m a countable torsion
  group, a periodic automorphism and a monotone choice of subgroups realize
  all sets of positive integers containing m. The orbit length is the genuine
  minimal period. The image counts one complete period starting at a selected
  element, so it only includes orbits meeting the chosen subgroup.
  [Blocks](Proofs/Blocks.lean), [DirectSum](Proofs/DirectSum.lean) and
  [Orbits](Proofs/Orbits.lean) give the construction.
* **fibre_rank** (§5.1). On a nonzero complex fibre of dimension at most
  lcm(m,r), the stated covariance, projection and no-fixed-difference
  relations force equality and give the rank of every sum of retained
  projections. [Eigenvectors](Proofs/Eigenvectors.lean) constructs one
  joint eigenline, [Fibres](Proofs/Fibres.lean) proves independence of
  its translates and [Rank](Proofs/Rank.lean) uses traces for the count.
* **rank_realization** (§§2 and 5.1). [Realization](Proofs/Realization.lean)
  links the two calculations. It includes a concrete finite-dimensional
  example of the algebraic relations for every m,r. Unitarity is unnecessary
  for the calculation. The witness is a linear model, with no assertion
  about its being a Koopman representation.

Block i, numbered from zero, uses width m·i! and multiplier i+1. Including
the value m again is harmless. Distinct increasing primes congruent to
one modulo the full period provide elements of that order. The shift
multiplies each coordinate by such an element b. Rescaling coordinate j by
b to the power −j puts the entire twist b to the power m·i! on the wraparound
edge as in the paper. All period and return calculations are proved directly.

## Transfer estimates

* **simultaneous_averaging** (§3.2). For a finite family of mean-zero bounded
  Hilbert-valued functions, one common sample controls the total squared
  error, the norms after adding the invariant components and all centered
  correlations. [Sampling](Proofs/Sampling.lean) inductively chooses a
  point making the cross term nonpositive instead of taking iid samples.
* **separated_times** and **uniform_estimate** (§3.2).
  [Layout](Proofs/Layout.lean) proves the progression estimate and the
  bound δ + 4η for every integer time under the partition and correlation
  hypotheses. The action-theoretic construction of these inputs remains
  external.

## Powers and spectral measures

* **signed_frequency** (§§3.1 and 6). [Signs](Proofs/Signs.lean) recovers the
  power and the signed tuple up to permutation, modulo a rotation subgroup.
  [Carriers](Proofs/Carriers.lean) proves Borel measurability by compact
  exhaustion of the spaces of injective tuples. The alphabet can be the
  finite disjoint union of the compact sets used at one stage, with weight
  one on the zeroth set and weight i on the ith set for i positive.
* **residual_separation** (§§4.2, 6 and 7). The input is a continuous map from
  a Baire space Y to the weak parameter space X and a tower of weakly
  continuous finite measures, increasing in absolute continuity along Y.
  A stage includes its summable weight. In the application these are
  **centered** types, since the constants cannot be separated under powers.
  For every nonempty open U in Y, the weak closure of its image must contain
  models with a contraction small on any prescribed finite family from a
  total set. Mass outside a signed carrier is bounded by the weighted
  squared norms of this contraction on a fixed sequence of unit-ball tests.
  This is the explicit hypothesis DenseModels. The intended contraction is
  the projection onto the pure rotation component.
  [DenseTests](Proofs/DenseTests.lean) passes from finite tests to small
  spectral mass. [Tests](Proofs/Tests.lean) proves the continuous separation
  criterion in both directions. [Residual](Proofs/Residual.lean),
  [Translations](Proofs/Translations.lean) and [Tower](Proofs/Tower.lean)
  give residual separation for all powers, rational translations and
  Haar measure, including passage through the countable sum.
* **factor_powers** (§7). [Powers](Proofs/Powers.lean) obtains a single conull
  Borel set for all nonzero powers, measurable left inverses there and
  equality of multiplicity laws for every dominated type. The multiplicity
  function takes values in the extended natural numbers.

The proofs do not construct Gaussian shifts, the group actions, direct
integrals or factor algebras. They do not prove the generic upper bound
or DenseModels for the actual systems, the separate disjointness of the
centered W summand, its infinite multiplicity, or mixing and rigidity.

## Checks

From this directory run

```sh
lake build
lake env lean CheckAxioms.lean
# Optional, from a full repository checkout
# python3 ../scripts/check_sources.py spectral-multiplicities-ergodic-transformations
```

Only Challenge contains intentional theorem placeholders. The audit checks
the proof modules and comparison targets against the standard axioms
`propext`, `Quot.sound` and `Classical.choice`. The statements and proofs
were developed and checked by Codex under Luca Blanchi's direction.
The Lean code is Apache-2.0. The source paper is CC BY 4.0.
See [paper/snapshot.json](paper/snapshot.json) for provenance.
Local checks do not imply Comparator verification or registry acceptance.
