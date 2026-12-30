# Rigidity of products and differentials and the torus bundle calculation

Lean 4 proofs of the orbit arguments in §§3 and 6 and the
integral matrix calculations in §4 of
[Homotopy Finiteness and Integral Simplicial Volume](https://hexagonmath.org/abs/2612.05966v3).
See the [source snapshot](paper/main.tex).

The product argument starts from graded linear data, a multiplicative
map into a fixed algebra, and perfect complementary pairings. It proves
rigidity along arcs and finiteness of the Euclidean orbit partition given
finite connectivity and piecewise smooth arc data.

For differentials, generator coordinates, the dual complex, and the
cohomological hypotheses are explicit inputs. The proof constructs a
continuous primitive in the derivation complex, and integrates it to an
automorphism preserving the distinguished subspace.

For the torus bundles, the formalization computes the characteristic
polynomial, gives integral bases reducing the exterior-square difference
to a projection of rank four and determines all values of the pairing
on its kernel. It does not construct the manifolds, identify their
cohomology via the Wang sequence or apply the entropy formula.

This is a partial formalization. It does not derive homotopy finiteness for
manifolds. See [COVERAGE.md](COVERAGE.md) and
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
