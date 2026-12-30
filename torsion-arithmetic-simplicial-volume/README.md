# Exceptional primes for simplicial volume

This Lean 4 project proves the support and torsion estimates of
Sections 4 and 5 with explicit duality and cohomology hypotheses, the
two uniform thresholds of Proposition 6.1 and the precision gap in [Torsion, Exceptional Primes and Stable
Integral Simplicial Volume](https://hexagonmath.org/abs/2612.05964v3).
See the [source snapshot](paper/main.tex).

For families of top classes indexed by covering degrees, the project
proves the stable vanishing and positivity criteria and the two-sided
growth estimate for products. The proof constructs a chain cross
product, derives the lower rank estimate from the ranks of the factors
and transfers cycles along finite topological coverings. The statement
map lists the geometric inputs on the factors and product orientations.

For every relative homology class over the p-adic field, cup pairings
against integral cocycles give a lower bound for the class volume. The
proof constructs a diagonal presentation of each pairing matrix. It
controls all the blocks simultaneously using a determinant estimate
above every real threshold.

For a fundamental class, the denominator and torsion estimates use an
explicit generator in top relative homology, cap injectivity at finite
precisions and split factors of integral cohomology. The proof derives
the numerical bounds for both p-adic volumes and the mod-p Betti sums.
The topological duality theorem for manifolds remains an input.

The large-prime comparison works for any simplicial set, including
the singular simplicial set of any space. It assumes only a cycle
generating a free cyclic integral homology group in the chosen degree
at least two. The proof constructs a degree test and derives both
thresholds directly for the fundamental class and its coefficient
changes. It also proves that the four volumes agree outside a finite
set, with a bound in terms of the rational volume and one integer
degree on a support attaining it.

The last part derives the simultaneous volume conclusions of the
prescription theorem from small integral cycles and cohomological
data. The cost-three argument uses the single-simplex obstruction
modulo four. Constructing the smooth manifolds and proving the
obstruction for the geometric models remain outside this project.

The proof bounds determinants by expanding paired faces and uses the
adjugate to correct a cycle. The lifting proof does not need Smith normal form or an
analysis of the connected components of a graph. For the precise scope and
relation to the manuscript see [COVERAGE.md](COVERAGE.md) and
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
singular cap operations adapt the same repository’s cap-products-simplicial-volume
project. The integral splitting and covering arguments adapt proofs from
simplicial-volumes-projective-lens-spaces. Both adaptations are local,
with no cross-project imports. The Lean files are under the repository Apache-2.0 licence. The included
paper is under CC BY 4.0. No human mathematical review or registry
acceptance is claimed.
