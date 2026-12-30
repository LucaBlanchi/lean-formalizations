# Finite Homomorphism Tests for Group Extensions and Subgroup Profiles of p-Groups

[Hexagon 2612.03179v2](https://hexagonmath.org/abs/2612.03179v2)

[Paper](paper/main.tex) · [Proof guide and scope](COVERAGE.md)

The Lean development proves the finite-test criterion of Theorem 1, the sibling tuples of Theorem 2, the binary bounds of Corollary 3 and Propositions 7 and 8 on test orders and character tables.

* `TwoProfiles.finiteTests` gives all five equivalent conditions for arbitrary finite quotients and positive exponents, including the representation type of the group ring. `counterexamples` constructs arbitrarily large families of split extensions whenever the criterion fails.
* `siblings` produces the stated number of isomorphism types for every prime and every degree at least two. The groups have the same counts in both directions for every test whose order is not divisible by their order.
* `lower`, `upper` and `tuplePair` give the binary profile bounds and a bijection matching all word relations of ordered tuples.
* `planeTests` and `cyclicTests` construct both induced families, prove the isomorphism-class lower bound for any choice of roots of the irreducibles and verify every test threshold for the base and induced groups.
* `sharpPair` gives one binary pair of order N = 2^(2n+2) with minimum test orders N/8 and N for every n ≥ 6.
* `powerMaps` proves that matching the ordinary character tables and powers recovers the group in the cyclic-action construction.

With the pinned toolchain in this directory run

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Challenge.lean is the standalone statement with one intentional hole per target. Solution.lean exports the proofs. The audit checks proof declarations and targets against Lean's three standard axioms.

Luca Blanchi directed the project. OpenAI Codex wrote and checked the Lean development. The paper is CC BY 4.0 and the Lean code follows the repository license.
