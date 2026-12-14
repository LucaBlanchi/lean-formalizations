# Independent semantic review of the operational three-bit base

Reviewed from source on 2026-12-12. This is a semantic correspondence audit of
the glue and physical backend, in addition to the already completed kernel
and standard-axiom checks. It does not claim that the still separately
integrating general `QuantumAGZClassification` endpoint has compiled.

## Result

No model mismatch, missing normalization, infimum-attainment assumption, or
unproved Gram-to-circuit converse was found in the reviewed three-bit chain.
The final statement is genuinely operational:

`readout_three_bit_nonNeedle (f : Cube 3 → Bool) (h : ¬ IsNeedle f) :
  ReadoutComputableInMod 2 f 2`.

This produces an actual finite-workspace, normalized, complex unitary
algorithm with two standard modulus-two bit-oracle calls and an exact fixed
computational-basis readout. It is not merely a feasible SDP, a zero value of
an error infimum, or a conditional statement about the missing algorithms.
The exclusion of singleton and complemented-singleton functions is explicit.

## Equal Gram matrices really give fixed unitaries

Source: `QuantumAGZGramUnitary.exists_unitary_of_equal_gram`.

The proof first defines linear combinations of each finite vector family.
Equality of every pairwise complex inner product gives equality of the norms
of all linear combinations. Therefore the map from the span of the first
family to the second is well defined, complex linear, and isometric. It is
extended to the whole finite-dimensional ambient Hilbert space, and the
resulting injective endomorphism is surjective because domain and codomain
are the same finite-dimensional complex space.

The output is one `LinearIsometryEquiv`, quantified before the individual
input. Thus the unitary is input independent. There is no assumption of
linear independence, nonsingular Gram matrices, or full-dimensional spans.
The proof handles singular and repeated vectors. The families live in the
same ambient space, as required for the extension/surjectivity step.

## PSD matrices supply normalized vector data

Source: `QuantumAGZGramAlgorithmData`.

`real_psd_columns` obtains a genuine real factorization `M = Bᵀ B` from
Mathlib's matrix C*-algebra positivity theorem. Its complex column vectors
have precisely the required complex Gram matrix. This is an existence
proof of the factorization, not a numerically asserted square root.

For `n` input bits, the first state has one occupied ancilla column for each
of the `n+1` phase labels, each with amplitude `1/sqrt(n+1)`. The code proves
its norm is exactly one, including the sum over `Option (Fin n)`. The factor
`1/(n+1)` in the certificate's initial Gram identity matches this
normalization. In the actual three-bit instances it is exactly `1/4`.

The intermediate family `b x` is constructed from the PSD factors. Its
Gram matrix equals the sum of the certificate matrices. Consequently its
diagonal norms equal those of the first post-query family; no independent
assumption that these states are normalized is necessary. The first fixed
unitary, once constructed, also establishes their normalization directly.
The second post-query Gram matrix is exactly the phase-weighted certificate
sum, with the complex conjugation orientation checked explicitly.

## Inactive and active phase labels are real bit queries

Source: `QuantumAGZTaggedPhaseEmbedding`, using
`QuantumAGZWorkspaceEmbedding.agzAnswerEquiv_sub` and the literal vendor
`modAddOracle` definition.

The vendor oracle is the standard permutation
`|i,b,w⟩ ↦ |i,b+x_i,w⟩` on a modulus-two answer register. Its amplitude formula
uses the inverse permutation `b-x_i`, which is the formula actually used by
the embedding proof. The answer-register identification with `Bool`
intertwines this operation with XOR.

An active phase label uses the normalized minus answer state at the selected
query index. An inactive label uses the normalized plus answer state at the
fixed index zero. The latter is invariant under either possible answer
shift, so inactivity is implemented without a nonexistent input bit or a
stronger oracle. The hypothesis `0<n` is needed to choose this fixed index;
it holds for all three-bit uses and is stated in the generic interface.

The workspace retains the complete label as a tag. Thus different labels
remain orthogonal even when their query indices agree. The embedding is a
complex linear isometry, with mass conservation proved by summation over
index, answer, and tag. Its intertwining theorem identifies one literal
bit-oracle call with one phase action on the encoded vectors. No input
information is placed into the embedding or initial state.

## Exact readout is constructed, not inferred from an infimum

Sources: `QuantumAGZGramAlgorithmFlag` and
`QuantumAGZGramAlgorithmReadout`.

A separate Boolean flag register has orthogonal zero-extensions for false
and true. The query embedding ignores this flag when choosing its phase
label, so either flag experiences exactly the same oracle action.

The first unitary maps the encoded first post-query states to the encoded
intermediate vectors. The second unitary maps the encoded second post-query
states to the same vectors tagged by `f x`. This second Gram identity holds
within an output class because the flag is unchanged, and between distinct
output classes because the certificate proves their inner product is zero.
Although the target family is described using `f x`, the equal-Gram theorem
constructs a single fixed unitary for the whole family; this does not give
the circuit input-dependent free gates.

The `ReadoutAlgorithm` is explicitly supplied with normalized `init`,
input-independent unitaries `U₀ = I`, `U₁`, `U₂`, and the fixed readout map
returning the flag. Expanding `runValue` shows exactly two oracle calls,
with the actual final state equal to the flagged target state. Every
incorrect-readout basis amplitude is proved zero. Because the final state
has unit norm, this is exact Born-probability-one computation.

No `sInf` occurs in this construction. In particular, it does not infer an
attaining exact algorithm from `quantumError = 0`.

## Classification, NPN transport, and arbitrary input functions

Sources: `QuantumAGZThreeBitReadout`, `QuantumAGZSmallBase`,
`QuantumAGZThreeBitFunctions`, and `QuantumAGZThreeBitBase`.

The truth-table convention is consistent throughout: code bit zero is input
000, and input coordinate zero is the most significant binary digit. The
explicit encoder/decoder inverse and `table_encode` bridge every literal
`f : Cube 3 → Bool` to its table, not a restricted subset of functions.
The certificates apply to tables 224 and 194 with the already audited
reversal of the paper's active query indices.

The parity-first branch uses an actual one-query two-coordinate XOR
algorithm, then one query for an affine function on the two remaining free
bits. `parityInput_reconstruct` verifies that the branch coordinates recover
the original input. The branch correctness condition is only required when
the first exact readout equals that branch label; the vendor `bind_fun`
constructs the coherent, deferred-measurement composition and counts the
queries as `1+1`. A guessed branch value is not supplied for free.

NPN transformations use three independently proved operational transports:
coordinate injection/permutation, XOR by a fixed input mask, and fixed
classical output post-processing. The mask is applied at the modulus-two
oracle by an input-independent unitary depending only on the fixed mask;
it costs no extra call to the unknown-input oracle. The order of mask and
permutation agrees with the literal `npnValue` definition. The EXACT1
representative is identified with table 22, and its actual two-query
algorithm is imported from the proved symmetric exact-query construction.
The two residual branches use the unconditional Gram certificates through
the operational converse above. The final function equality transports the
complete exact algorithm back to `f`.

The one- and two-bit base modules separately reduce non-needle functions to
constants and affine functions respectively. Their stated query counts are
zero and one, with no claim about a zero-bit register. Padding used for
constants is a proved oracle-invariant-state construction in the vendor
composition library.

## Boundary of this review

All reviewed endpoints and their transitive proofs have the standard axiom
set `propext`, `Classical.choice`, `Quot.sound`; no custom SDP-converse axiom,
`native_decide`, or admitted proof is used. This review does not itself
rebuild the supplement and does not certify the still separately integrating
induction/classification theorem for arbitrary numbers of bits. That final
endpoint must be confirmed by its owner and included in the eventual root
kernel/axiom audit before extending the publication's formalization claim.
