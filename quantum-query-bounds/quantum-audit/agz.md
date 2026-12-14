# Exact-query classification: proof dependencies and source provenance

## Target and boundary

The article uses the universal upper: every Boolean function other than a
singleton indicator or its complement is exactly computable with n−1 bit
queries. Together with the already proved singleton optimum, this gives the
worst-function error at the one-missing-character budget. The singleton
optimum alone does not give the universal upper, and a zero infimum alone is
not an exact algorithm witness for use in circuit composition.

The external classification is Theorem 14 in arXiv:1404.1684v3 and Theorem 6
in the published Quantum Information and Computation article (2015). Both
actual versions were inspected. The manuscript's theorem number refers to the
published version and is correct.

## Pinned reusable proofs

The 24-module import closure of SymmetricExactQuery has been compiled on the
unchanged Quantum Lean/Mathlib versions. Exact source fingerprints and source
repository revisions are recorded in third-party/formal-papers/agz-provenance.json.
The three repositories are Formal Papers, cslib-frontier and cslib; their
licenses and source notices are retained. The mathematical namespaces remain
PaperLib and Cslib; only module paths are relocated under QuantumAGZVendor.

The imported results include an actual modular-addition query model,
computational-basis readout algorithms, coherent conditional composition,
subinstances, input negations, full classical interrogation, one-query XOR,
the AIS pair finder and the AIS exact-weight upper algorithm. The recursive
axiom audit of the pair finder, exact-weight algorithm, composition and XOR
permits only propext, Classical.choice and Quot.sound.

Important model restriction: the generic `ExactQuantumComputableIn` permits
an existential answer modulus. It is not used as a standard bit-query upper.
The operational bridge is explicitly for `ReadoutComputableInMod 2`, preserves
the query count, and constructs an actual PhysicalBitCircuit and complete
final instrument.

Compatibility adaptations are recorded in agz-port.diff. They replace newer
zero-extension isometries by a directly proved finite complex isometry,
prove the Boolean List.ofFn count by induction, adapt one strong-induction
branch name, and omit unused annotations for a newer membership tactic.
No mathematical assertion is substituted for an unavailable proof.

## New supporting proofs

- Equal Gram matrices of finite vector families give a single genuine
  input-independent unitary mapping the first family to the second.
- The high threshold is exactly computable at modulus 2 in n−1 queries for
  n≥3. This is a new direct proof using the verified AIS pair finder.
  The analogous n=2 assertion is false (it would compute OR₂ in one query).
- Exceptional faces have compatible baseline values in dimension at least
  four; this is proved using points outside the two exceptional inputs.

## Completed classification and physical maximum

The three-bit base is proved for every Boolean truth table. Kernel-checked
finite classification, two rational MJM certificates, the exact Gram-to-readout
construction and actual parity/EXACT algorithms supply real modulus-two
algorithm witnesses. No sInf attainment is presumed.

For n≥4, if one coordinate has two non-needle restrictions, query that bit and
use induction. Otherwise choose a needle face at each coordinate. Their common
baseline permits input/output normalization. The selected exceptional data
split into all-zero, all-one and mixed cases. The first is a singleton or NAE;
the second is a complemented exact-weight or threshold predicate; the mixed
case has a constant unequal-bit branch and a non-needle equal-bit diagonal.
Actual NAE/EXACT/THRESHOLD algorithms and the XOR/induction construction finish
all cases. No uniqueness assertion for the selected faces is needed.

`readout_nonNeedle n hn f hf` is unconditional apart from n>0 and non-needle f.
Its explicit modulus-two readout witness is mapped to a physical circuit with
the same query count. Singleton and cosingleton exact errors then give
`worstQuantumError_one_missing_exact`, the precise unrestricted formula in
the manuscript. All endpoints use only the standard three axioms. The
independent semantic review and final source reproduction are recorded
separately; claims.json is the coverage authority.
