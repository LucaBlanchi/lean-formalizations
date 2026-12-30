# Simplicial volumes of projective and lens spaces

This Lean 4 project proves Theorems 1, 2 and 9, Proposition 7 and Corollary 8 of
[Integral and p-Adic Simplicial Volumes of Real Projective Spaces and Lens Spaces](https://hexagonmath.org/abs/2612.03086v1).
The source snapshot is [paper/main.tex](paper/main.tex).

For real projective space the minimum number of singular simplices
modulo two is 2^k in dimensions 2k and 2k+1. In odd dimensions this
also gives the exact integral and 2-adic integral volumes. For lens spaces
of dimension 2k+1 with k positive the mod-two value is 3·2^(k−1) when
four divides the order. The 2-adic integral lower bound is 2^(k+1)
when eight divides it.

For order 2^a with k ≥ a ≥ 3 the rational 2-adic volume is 2^a.
The two strict inequalities therefore hold on the same closed space.
For example the values in dimension seven and order eight are 8, 12,
and at least 16.

For every prime p and order p^a, the weightless volume modulo p^b
in dimension three lies between 1/2 and 15 times min(a,b) log₂ p.
The p-adic integral volume in that dimension lies between 1/2 and 15
times log₂ p. In every fixed odd dimension at least three, the p-adic
integral volume exceeds the weightless mod-p volume by a fixed positive
amount for all sufficiently large a. In dimension three the gap is
at least p⁻⁵ for every a ≥ 6.

At each fixed coefficient precision b, both the support minimum and
the volume for the quotient p-adic norm eventually become constant as
a grows. A common sequence of precisions gives arbitrarily many distinct
values simultaneously for both norms in every odd dimension at least three.

For every prime p a single closed connected product of lens spaces
has rational p-adic volume strictly below the weightless mod-p volume,
which in turn is strictly below the integral p-adic volume. These are
products of a (2k+1)-dimensional lens of order p and a three-dimensional
lens of order p^a. The proof constructs Euclidean charts and an integral
orientation, and verifies the bounds for either orientation.

For disc bundles over the two-sphere of Euler number p^a, the integral
p-adic volume eventually exceeds the weightless mod-p volume by a fixed
positive amount. In the proof a single filling on the base works for
every positive multiple of p as Euler number.

The development constructs the topological quotients and their
fundamental classes. It reads singular cycles as bar chains and realizes
words coherently by singular simplices, proves the precision-four
obstruction and compresses an odd sphere generator to one simplex.
Boundary matrix minors give the torsion estimate and integral divided
shuffles turn short loop fillings into higher-dimensional cycles.
See [COVERAGE.md](COVERAGE.md) and
[PROOF-DIFFERENCES.md](PROOF-DIFFERENCES.md).

## Reproduction

From this directory with elan installed, run

    lake exe cache get
    lake build
    lake env lean CheckAxioms.lean

The toolchain and Mathlib dependency are pinned. The check scans all
declarations originating in Solution and Proofs, including generated ones.
Only propext, Classical.choice and Quot.sound are permitted. Challenge
contains one intentional proof placeholder for each comparison target.
Solution imports the proof tree only. The local audit does not replace
running Comparator on Linux against the exact repository revision.

## Provenance and review

Luca Blanchi directed the project. OpenAI Codex (GPT-6) wrote and checked
the Lean development using Mathlib and the Palomar project template. The
singular machinery adapts work from the same repository on cap products
and the two-face involution from product inequalities. There are no
inter-project imports. The Lean files are under the repository Apache-2.0 licence. The included
paper is under CC BY 4.0. No human mathematical review or registry
acceptance is claimed.
