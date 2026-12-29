# Statement map

The [snapshot](paper/main.tex) is identified by [snapshot.json](paper/snapshot.json). Declarations below are in AdditionDefects. In the chain definitions false permits either summand and true requires the immediately preceding term. Indices start at zero and the length is the number of additions. The functions length and defect are used on positive inputs only.

| Manuscript | Comparison target in Solution | Proof |
| --- | --- | --- |
| Theorem 1 | closure_identity | All four equalities. Closure identifies both closures with padded defects. Stability decomposes that set as the stable defects plus nonnegative integers. |
| Lemma 2 | deletion | Increasing identifies the increasing-chain set with the padded set by sorting ordinary chains and appending three increasing steps. Deletion proves both inclusions. |
| Corollary 3 | stable_extension | Stability. The extension is written as 2^k n + n. The atTop assertion on natural indices means all sufficiently large k. |
| Section 3, ordinary and star examples | admissibility | Admissible proves the binary method by induction on the half-size integer. |
| Theorem 4 | initial_segments | An order isomorphism with the underlying order of the ordinal ω^k, including k = 0. The stable flag is independent of the choice of chain family. |
| Section 3, iterated derivatives | iterated_derivative | Global proves the translation identity for every natural iterate. |
| Section 3, order type of the closure | global_type | Global proves order type ω^ω for every intermediate set between the stable defects and the closure. The inclusion for the closure itself follows from stable_subset and subset_closure. |

## Proof differences

Bound controls the number of distinct normalized entries using prefix maxima, allowing unsorted chains. Projection extracts a limit in a fixed finite-dimensional cube. Dyadic proves that eventually every two-operand relation agrees with a relation among the limits after some summands are dropped. Compression removes zeros and copies while preserving the previous-term condition for star chains. The projected endpoint is at most the initial one, which also excludes descending sequences of defects in Family.

Theorem 4 uses a length function L rather than carrying a family of chains. Admissible assumes an ordinary chain of length L(n) for every positive n, together with the two inequalities of Section 3. Every admissible family's minimum lengths have these properties. No closure property of the family is assumed. The binary population count is the sum of the base-two digits.

Blocks separates consecutive blocks by using every other block and bounds the type from above using deletion. Binary and Initial prove the lower bound internally. For an ordinary stable integer attaining the binary bound, sufficiently long doublings followed by adding 1 preserve both properties. These witnesses have identical lengths and stability in every admissible family. Recursion gives the lexicographic blocks of type ω^k.

The compact-set reformulation, the one-based ordinal enumeration formula and the historical discussion are outside the comparison targets. The formalized identities concern the actual topological derived sets and order types. No external addition-chain theorem is assumed.
