# Independent semantic review of the constructive AGZ classification

## Scope and status

Reviewed the source of `QuantumAGZNeedles`, `FaceCompatibility`,
`NormalizeFaces`, `FaceCases`, `AllOneFaces`, `MixedFaces`, `MixedDiagonal`,
`NAE`, `Restrictions`, and `NormalizedData`. After the model agent confirmed
the final modules GREEN and frozen, also reviewed `NormalizedAlgorithms`,
`XorRestriction`, and `QuantumAGZClassification`.

Followed the final interfaces through the actual one-, two-, and three-bit
bases, the modulus-two readout-to-physical bridge, and
`QuantumQueryOneMissingMaximum`.

This review did not edit proof sources or repeat the already successful
compilation. It checks statement strength, mathematical case coverage,
normalization, dimension boundaries, and operational use of the lemmas.

**Verdict:** no semantic gap or hidden classification assumption found.
The final endpoint is the actual algorithm statement
`readout_nonNeedle n hn f hf : ReadoutComputableInMod 2 f (n−1)`, with
`hn : 0<n` and `hf : ¬IsNeedle f`.

## Meaning of the exceptional class

`IsNeedle f` means one exceptional input p, with value !b, and value b at
all other inputs. For a Boolean cube of positive dimension these are exactly
singletons and cosingletons, including their input negations. The definition
contains no query-complexity condition.

`FaceNeedle` explicitly puts the exceptional point on the selected face and
specifies its baseline and flipped value on every point of that face.
The restriction/face equivalence uses insertion and deletion of the fixed
coordinate, so it is about the entire smaller Boolean cube, not a promise
on an unspecified subset.

Constants are not incorrectly excluded: they are non-needles on cubes of
positive dimension and receive exact algorithms in the small bases or the
induction. The n=0 boundary is explicitly excluded by the final readout
statement; the vendor readout workspace has query index `Fin n`.

## Common baseline and normalization

For different coordinates i,j in dimension at least four, the intersection
of the selected faces has two further free coordinates. The proof constructs
a point whose pair of free bits differs from both exceptional points. At
this point both face formulas give their baseline, forcing those baselines
to agree.

The condition n≥4 is essential. On three bits, majority has an AND face at
x_i=0 with baseline zero and an OR face at x_j=1 with baseline one. The
classification correctly treats dimensions one, two, and three separately
before applying compatibility.

The construction chooses one exceptional face for each coordinate and proves
that the chosen baselines agree. It assumes no uniqueness of the chosen
coordinate value or exceptional-face representation. Indeed NAE is a useful
counterexample to such uniqueness: both faces of every coordinate are
needles, with the same baseline. The proof remains valid for arbitrary
choices among them.

The input mask x↦x XOR b is an involution. It sends each chosen original
face x_i=b_i to x_i=0. One global output complement, used exactly when the
original common baseline is zero, makes every selected baseline one and
every selected exception zero. Exceptional points and their on-face
conditions are transported explicitly.

The non-needle hypothesis is transported through this bijection and output
complement. The reverse algorithm transformation uses the proved
modulus-two mask composition and output postprocessing, preserving the
query count. No arbitrary truth-table bijection is used as a free query
operation.

## Completeness of the normalized cases

The data structure only specifies actual values on zero faces. It leaves
the all-one input unconstrained; subsequent proofs explicitly split on its
value.

If an exception point for face i has bit j equal to zero, that point is also
a zero-valued point of face j, so it must equal face j's exception. This
proves symmetry of the off-diagonal exception bits rather than assuming it.

The structural split is exhaustive: all off-diagonal bits zero, all one,
or a row containing both values. If no row is mixed and some off-diagonal
bit is one, its whole row is one; symmetry propagates a one into every
other row, making those rows one as well.

### All-zero case

Every selected exception is the all-zero input. The face data determine f
away from the all-one input. If that final value were one, f would be the
needle with all-zero exception. The preserved global non-needle hypothesis
therefore forces the final value to be zero, giving NAE exactly.

The NAE algorithm reads n−1 pair parities relative to one anchor and
postprocesses whether any differ. Each parity is an actual one-query
Deutsch readout; constants and the empty parity list are handled correctly.
The non-needle assumption is genuinely necessary here and is not dropped
by the final induction.

### All-one case

The selected exceptions are exactly the inputs with one zero. Counting
zero coordinates determines all values outside the all-one input. Its two
possible values give the complement of EXACT_{N−1}, or the complement of
THRESHOLD_{N−1}, for the original dimension N.

Both branches use actual fixed-modulus-two readout algorithms. The threshold
boundary N≥3 is present; omitting it would incorrectly include OR₂ at one
query. The final induction only invokes this case at N≥4.

### Mixed case and four distinct witnesses

The mixed row supplies distinct i,j,k: j≠k is derived from its opposite
exception bits, not silently assumed. Dimension at least four supplies l
outside {i,j,k}.

On the unequal-bit branch x_i≠x_j, the function is constantly one. On the
equal-bit subspace the proof gives two zero-valued exception points and two
one-valued points: all zero, and all zero with bit l changed to one.
The zero points differ at i; the one points differ at l. The changed point
still differs from the exception at k because l≠k. Opposite output values
also force all cross-pair distinctions, so there really are four distinct
witnesses.

The resulting diagonal function is proved non-needle, not inferred merely
from the original function being non-needle. An explicit cube/diagonal
bijection transfers this combinatorial property. A Deutsch query then
selects the unequal constant branch or the equal diagonal branch. The latter
uses the smaller actual algorithm on the remaining coordinate variables;
no extra query to the identified coordinate is introduced.

## Induction, bases, and operational strength

When some coordinate has two non-needle restrictions, the induction computes
both in N−2 queries and a first ordinary query chooses between them. The
reconstruction identity includes every input. When every coordinate has a
needle restriction, normalization and the complete case split above apply.
Every recursive call lowers dimension by one; its positive dimension and
query arithmetic are explicit.

The three-bit base is not an assumed query classification. It exhausts the
256 actual truth tables, constructs parity-first affine branches and NPN
transports, uses the verified EXACT algorithm, and consumes the two exact
PSD Gram certificates through the operational two-query converse. The map
from an arbitrary Boolean function to its encoded table has a proved
pointwise inverse, so no functions are omitted by the finite classification.

All upper results retain the literal `ReadoutComputableInMod 2` witness.
They do not weaken to existence of an unspecified answer modulus, and do
not infer an exact algorithm from an infimum equal to zero.

## Final physical maximum

`quantumError_one_missing_nonNeedle_zero` converts the actual readout
witness to a normalized standard bit-query physical circuit. The explicit
workspace embedding identifies the modulus-two and Boolean answer oracles,
extends unitaries without adding queries, and extends the readout only onto
zero-amplitude unused coordinates.

For needles, the two baseline orientations are identified respectively with
a singleton and a cosingleton, whose physical optima were already proved
exact. The final maximum splits each individual f into these two cases,
then takes the supremum of its individual optimum. The reverse inequality
uses one actual singleton witness. There is no interchange of infimum and
supremum or common-algorithm assumption.

Thus `worstQuantumError_one_missing_exact n hn` is the claimed actual
worst-function equality for every n>0. The exclusion of n=0 is correct: its
cube has only constant targets and would not satisfy the positive formula.

## Independent finite sanity check

As a separate semantic check, exhaustively enumerated all 65,536 four-bit
truth tables and every possible selection of exceptional coordinate faces
for each eligible table. There were 720 eligible tables and 960 selected-face
configurations: 64 all-zero, 64 all-one, and 832 mixed configurations.
All common-baseline checks, mixed cross-branch constants, and four-witness
diagonal checks passed. This check is supplementary; the classification
proof itself is the Lean proof in arbitrary dimension.

No remaining gap was found in the AGZ classification or its use for the
one-missing-character unrestricted maximum. This audit makes no claim to
formalize the separate cited Hamming-weight upper algorithm.
