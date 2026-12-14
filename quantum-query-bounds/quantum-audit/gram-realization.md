# Operational realization of two-query Gram certificates

`QuantumAGZGramAlgorithmReadout.readout_of_two_query_gram` proves a literal
`PaperLib.QueryComplexity.ReadoutComputableInMod 2 f 2` witness, for n>0.
It does not infer a witness from an infimum equal to zero.

## Certificate contract

The input is a family of actual real matrices M_i indexed by
`Option (Fin n)`, with:

1. Every M_i is positive semidefinite.
2. The summed matrix has entries
   `(n+1)^(-1) ∑_i optionPhase i x * optionPhase i y`.
3. For every pair x,y with different Boolean outputs,
   `∑_i optionPhase i x * optionPhase i y * M_i x y = 0`.

These are finite algebraic conditions. Neither a quantum algorithm nor a
query-classification theorem occurs among the assumptions.

## Construction

`QuantumAGZGramAlgorithmData` obtains real column vectors with Gram M_i
using the proved C*-algebra Gram factorization. It explicitly constructs a
normalized initial vector with equal amplitudes on the n+1 query labels,
and next-stage vectors from the factor columns. It proves equality of the
first-query Gram matrices and the cross-output orthogonality of the
second-query vectors. All conjugations and the factor (n+1)^(-1) are checked.

`QuantumAGZGramAlgorithmFlag` embeds a vector into a selected Boolean flag
sector by extension by zero. It proves norm preservation, the full inner
product formula for equal or different flags, and commutation with the
labelled phase query.

The operational proof uses the actual binary modular-addition oracle. The
separate proved `taggedPhaseEmbedding` represents active labels using the
minus answer state and the inactive label using the plus answer state at a
fixed valid index. The ancillary label distinguishes these sectors. Thus
inactive queries require no hypothetical controlled oracle. The n>0
hypothesis supplies the fixed valid index; it is not suppressed.

Two applications of `exists_unitary_of_equal_gram` produce genuine
input-independent unitaries:

- U₁ maps the whole first-oracle-output family to the desired factor-column
  family, simultaneously for every input.
- U₂ maps the whole second-oracle-output family to vectors carrying f(x) in
  the output flag. Equality of Gram matrices here follows from the proved
  cross-class orthogonality and flag-sector inner products.

There is one U₁ and one U₂ for all inputs, not a separately chosen operation
for each input. Although the target family uses the known truth table f,
the resulting readout itself is the fixed computational-basis flag map.

The exact readout algorithm has U₀ equal to the identity, then two oracle
calls separated by U₁ and followed by U₂. Its initial state is normalized,
and every final amplitude whose flag disagrees with f(x) is proved zero.
The tagged embedding is used to specify vectors; it is not silently called
as a nonunitary physical operation. The two implemented intermediate maps
are full-space unitaries furnished by the equal-Gram theorem.

## Scope and trust

The endpoint is general enough to consume the two checked three-bit
rational certificates. Their concrete matrix identities and PSD proofs
remain separate from the operational converse.

`QuantumAGZGramAlgorithmData`, `QuantumAGZGramAlgorithmFlag`, and
`QuantumAGZGramAlgorithmReadout` compile on the pinned project. The printed
endpoint axiom sets are exactly `propext`, `Classical.choice`, and
`Quot.sound`. No new axiom, certificate-as-algorithm assumption, or
classification hypothesis was introduced.
