# Integral and 2-adic bounds in the cyclic bar complex

This Lean 4 project proves the chain calculations behind Theorem 1 of
[Integral and p-Adic Simplicial Volumes of Real Projective Spaces and Lens Spaces](https://hexagonmath.org/abs/2612.03086v1).
The source snapshot is [paper/main.tex](paper/main.tex).

In the unnormalized bar complex of the cyclic group of order two, the
minimum length of a detected cycle modulo two is 2^k in degrees 2k and
2k+1. In odd degree this also gives the exact minimum mass for integral
and 2-adic integral coefficients. For order divisible by four, degree
2k+1 with k positive, the mod-two minimum is 3·2^(k−1). For order
divisible by eight, the 2-adic mass is at least 2^(k+1). The proof
includes the classification of three-word mod-two cycles and the full
obstruction to a sufficiently cheap lift modulo four.

Detection is by powers of the carry cocycle followed in odd degree by
parity. The comparison with singular cycles of the manifolds is outside
this project. See [COVERAGE.md](COVERAGE.md) and
[PROOF-DIFFERENCES.md](PROOF-DIFFERENCES.md) for precise qualifications.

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
