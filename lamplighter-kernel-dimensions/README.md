# An Elementary Proof That Every Nonnegative Real Number Is an L²-Betti Number

[Manuscript](paper/main.tex) · [Hexagon v2](https://hexagonmath.org/abs/2612.07312v2) · [Statements](Challenge.lean) · [Solutions](Solution.lean)

The scope is algebraic. An L²-Betti number means the trace of the kernel projection
of a finite group-ring matrix, as in §1. The proof uses integral coefficients.

| Manuscript | Comparison target | Content |
| --- | --- | --- |
| Theorem 1 | `LampKernel.scalar_realization` | One fixed element of ℤF₃, all x ∈ [0,1/8], quotient with the stated central extension |
| §1, following paragraph | `LampKernel.all_nonnegative` | All r ≥ 0 using a diagonal matrix of size 8 + ⌊r⌋ |
| §1, generator count | `LampKernel.need_three` | No surjection from F₂, via a quotient of order eight and exponent two |

## Reading the statements

A group ring element is a finitely supported integer coefficient function on
the free group. The convolution sums use the image of each word in the chosen
quotient, so coincident images contribute with their full multiplicity.
`CentralExtension` specifies the multiplication of the quotient in lamp
coordinates, a surjective map and its exact two-element central kernel.
`HasDimension` characterizes the projection of δ₁ by kernel membership
and orthogonality of the residual to every kernel vector. The complex inner
product is linear in the second variable. Its diagonal value equals the
coefficient at the identity. `HasMatrixDimension` does the same for each
coordinate point mass and sums the diagonal entries.

## Proof map

- §2. [Cocycle](Proofs/Cocycle.lean), [Deck](Proofs/Deck.lean) and
  [Model](Proofs/Model.lean) construct the group and verify the relations.
  [Quotient](Proofs/Quotient.lean) proves generation and
  [Word](Proofs/Word.lean) checks the ten-term expansion of 4A.
- §3. [Regular](Proofs/Regular.lean), [Cuts](Proofs/Cuts.lean) and
  [Blocks](Proofs/Blocks.lean) work on complex ℓ²(G).
  [Resolution](Proofs/Resolution.lean) proves norm convergence of the partial
  resolutions of every δ_g. The Lean index n corresponds to interval length n+1.
- [Interval](Proofs/Interval.lean) proves the boundary condition and solves
  the recurrence in both directions. [System](Proofs/System.lean) obtains
  the recurrence by projecting the operator equation. [Lift](Proofs/Lift.lean)
  proves that the lifted solution lies in the global kernel.
- [Diagonal](Proofs/Diagonal.lean), [Trace](Proofs/Trace.lean) and
  [Projection](Proofs/Projection.lean) compute the projection trace. Instead of
  normalizing the lift by √(n+1), the proof pairs it against the projection of
  δ₁. Each of the n+1 coordinates contributes the trace of the initial-data
  projection divided by n+1. Cross terms vanish by the shift coordinate.
  This proves the trace formula directly, without a general von Neumann algebra API.
- [Digits](Proofs/Digits.lean) handles the binary expansion, including both
  endpoints. [Matrix](Proofs/Matrix.lean) and [Rank](Proofs/Rank.lean) give
  the two consequences.

## Checks

From this directory run

```sh
lake build
lake env lean CheckAxioms.lean
# Optional, from a full repository checkout
# python3 ../scripts/check_sources.py lamplighter-kernel-dimensions
```

Only Challenge contains intentional theorem placeholders. The audit checks
the proof modules and all comparison targets for dependencies beyond
`propext`, `Quot.sound` and `Classical.choice`. The statements and proofs
were developed and checked by Codex under Luca Blanchi's direction.
The Lean code is Apache-2.0. The source paper is CC BY 4.0.
The snapshot provenance is in [paper/snapshot.json](paper/snapshot.json).
Local checks do not imply Comparator verification or registry acceptance.
