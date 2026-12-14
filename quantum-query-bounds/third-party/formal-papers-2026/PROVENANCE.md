# Gram–Schmidt Walk proof

Upstream: google-deepmind/formal-papers-2026, commit
`704d409a167f1834d9c4b31e8c03bba27373ed83`.

Original path: `arxiv/2601.17145/Papers/arxiv_2601_17145/GramSchmidtWalk.lean`.
Code license: Apache-2.0. Original mathematical paper attribution and CC BY 4.0
notice remain in the extracted source header. No endorsement is implied.

`AiMath/QuantumGSWCore.lean` extracts the algorithm and CoreProperties,
omitting unrelated augmented-design results. It replaces the paper-specific
Defs import by Mathlib imports and the identical sign predicate, renames the
namespace, and adapts `Nat.strong_induction_on` branch names and
`ENNReal.tsum_comm` to our pinned Lean/Mathlib versions. The actual covariance
theorem is compiled and its recursive axiom dependencies checked, rather than
accepted on the basis of upstream metadata.

`QuantumGSWFinite.lean` supplies the finite-law bridge; its compact-support
integrability proof is adapted from the same upstream source.
