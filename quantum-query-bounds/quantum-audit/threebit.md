# Three-bit finite classification and two residual Gram certificates

## Scope

`QuantumAGZThreeBit` is a purely combinatorial classification of the 256
three-variable Boolean truth tables. `QuantumAGZThreeBitCertificates` supplies
actual rational positive-semidefinite matrices for the two residual NPN
classes. These modules do not assume any converse from SDP feasibility to a
physical circuit. That converse is a separate theorem owned by the physical
model block; only composition with it establishes a two-query algorithm.

## Classification and conventions

Truth-table bit 0 is input 000 and bit 7 is input 111. Coordinate 0 is the
most significant input bit. The exhaustive theorem is checked by Lean's
kernel using `decide`, never `native_decide`:

- a singleton or complemented singleton (`IsNeedle`);
- first querying a pair parity and then an affine function on each branch;
- an NPN image of EXACT1 (table 22);
- an NPN image of table 224, `x₀ ∧ (x₁ ∨ x₂)`;
- an NPN image of table 194,
  `(x₀ ∧ x₁) ∨ (¬x₀ ∧ ¬x₁ ∧ x₂)`.

The initially proposed classification omitting the last two classes is false.
The parity-first case covers 128 tables; the two residual NPN classes each
contain 48. No quantum complexity claim is encoded in the finite classifier.

The bridge `QuantumAGZThreeBitFunctions.encode` assigns a table to every
literal function `f : Cube 3 → Bool`, and `table_encode` proves pointwise
agreement. `function_classification` therefore covers all such functions,
not merely separately supplied table codes. The natural-number encoding
identities are kernel-checked on vectors indexed by `Fin 8` and transferred
through the explicit input encoder/decoder inverse.

## Source of the Gram certificates

Montanaro, Jozsa and Mitchison, *On exact quantum query complexity*,
arXiv:1111.0475, §§6.2.1–6.2.2, printed p.12:
<https://people.maths.bris.ac.uk/~csxam/papers/exactqc.pdf>.

The paper's function numbers 7 and 67 use the opposite truth-table numbering
convention. They correspond here to tables 224 and 194. The active query bits
are also reversed: our `none, some 0, some 1, some 2` use the paper's matrices
`M₀, M₃, M₂, M₁` respectively. Failing to reverse this order violates the
cross-output orthogonality identity.

The published eigenvectors are explicitly not normalized or orthogonalized.
Each eigenspace projector was reconstructed exactly as
`V (Vᵀ V)⁻¹ Vᵀ`, and independently by rational Gram–Schmidt. The two exact
calculations agree. Their resulting positive weighted rank-one decompositions
are written explicitly in Lean; the verifier never calls an eigensolver.

## Kernel-checked matrix facts

For each of the two functions, `M : Option (Fin 3) → Matrix (Cube 3) (Cube 3) ℝ`
satisfies unconditionally:

1. Every `M i` is positive semidefinite. The proof writes it as a sum of
   nonnegative rational multiples of genuine outer products.
2. For all `x,y`,
   `Σᵢ Mᵢ(x,y) = (1/4) Σᵢ phaseᵢ(x) phaseᵢ(y)`.
3. If `f x ≠ f y`, then
   `Σᵢ phaseᵢ(x) phaseᵢ(y) Mᵢ(x,y) = 0`.

The identities are checked with `decide +kernel` over rational numbers and
transported to the reals by the rational ring homomorphism. The PSD argument
uses Mathlib's rank-one PSD theorem and closure under nonnegative scaling and
finite sums. All six exported matrix facts have exactly the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.

The condition required for exact readout is the implication in item 3;
we make no unsupported claim that every within-class Gram entry is nonzero.

## Independent development check

`python3 quantum-audit/threebit-certificate-check.py` uses only Python's
standard-library `Fraction`, with no floating-point tolerance or third-party
packages. It independently reconstructs the published projectors, checks the
positive rank-one decompositions, the initial Gram identity, cross-output
zeros, and unit diagonals. It is an auxiliary audit tool; the Lean proof does
not depend on running it or trusting its output.
