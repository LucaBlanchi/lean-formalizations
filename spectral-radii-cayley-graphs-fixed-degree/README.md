# Spectral Radii of Cayley Graphs of Fixed Degree

[Hexagon 2612.10263v1](https://hexagonmath.org/abs/2612.10263v1)

The Lean theorem [`SpectralRadii.fixed_degree_range`](Solution.lean) proves
Theorem 1 of the [manuscript](paper/main.tex). For every sufficiently large
degree d the spectral radii of simple random walks on infinite residually
finite groups fill exactly [2√(d−1)/d, 1]. The generators are distinct,
nonidentity and closed under inversion. The radius is defined by the
even return limit.

For **Kassabov and Pak, Open Problem 7.1**, the project also gives
a realization by involutions in all sufficiently large degrees for
each fixed radius in (0,1]. This second construction admits a common
threshold on compact subintervals of (0,1).

See [COVERAGE.md](COVERAGE.md) for the precise correspondence, the
alternative proofs and the distinctions between the two realizations. The manuscript
revision and checksum are in [paper/snapshot.json](paper/snapshot.json).

## Verification

With the pinned Lean and Mathlib revisions, run from this directory

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
# Optional, from a full repository checkout
# python3 ../scripts/check_sources.py spectral-radii-cayley-graphs-fixed-degree
```

[Challenge.lean](Challenge.lean) contains eight independent statement
placeholders and imports only Mathlib. [Solution.lean](Solution.lean)
exports the corresponding proofs. CheckAxioms checks all declarations in
the proof modules and reports the dependencies of each comparison target.
Local builds do not imply a Linux Comparator check or registry acceptance.

Luca Blanchi directed the project. OpenAI Codex wrote and checked the Lean
development. No human mathematical review is claimed. The Lean code is
Apache-2.0 and the manuscript is CC BY 4.0.
