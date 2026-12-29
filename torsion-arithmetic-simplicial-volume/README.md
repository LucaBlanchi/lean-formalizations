# Exceptional primes for simplicial volume

This Lean 4 project proves the two uniform thresholds of Proposition 6.1
and the precision gap following it in [Torsion, Exceptional Primes and Stable
Integral Simplicial Volume](https://hexagonmath.org/abs/2612.05964v3).
See the [source snapshot](paper/main.tex).

The main comparison applies to arbitrary spaces, using all continuous
singular simplices and their full alternating boundaries. Instead of a
manifold hypothesis, an integer-valued cochain specifies degree. Admissible
cycles are exactly those with evaluation one. The hypotheses fix the least
sizes over the rationals and modulo p. The conclusions use the actual
p-adic norms on the integers and field.

The proof bounds determinants by expanding paired faces and uses the
adjugate to correct a cycle. It does not need Smith normal form or an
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
Lean files are under the repository Apache-2.0 licence. The included
paper is under CC BY 4.0. No human mathematical review or registry
acceptance is claimed.
