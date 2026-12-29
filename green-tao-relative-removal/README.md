# A Short Proof of the Green–Tao Theorem

Lean formalization of the main result of [the preprint](https://hexagonmath.org/abs/2612.07368v2). Every subset of the primes of positive upper relative density contains progressions of every finite length with positive common difference. The project also proves the finite Szemerédi theorem, uniform relative simplex removal on a common alphabet, and the relative progression theorem. The sieve estimates cover the linear forms used to count progressions.

The two main comparison targets are `SimplexRemoval.Sieve.green_tao` and `SimplexRemoval.Sieve.szemeredi`. Their statements use only standard Mathlib definitions. See [the final proofs](Proofs/GreenTao.lean) and [coverage and proof differences](COVERAGE.md).

Run from this directory with the pinned Lean and Mathlib versions.

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

[Coverage](COVERAGE.md) maps the ten comparison targets to the source. Challenge.lean specifies the targets independently with intentional holes. Solution.lean exports the proofs. CheckAxioms.lean checks the proof modules and solution against Lean's standard axiom list. The [manuscript](paper/main.tex) and [snapshot](paper/snapshot.json) fix the source.
