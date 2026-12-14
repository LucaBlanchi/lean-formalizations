# Binary exact readout for THRESHOLD_{n−1}

`AiMath.QuantumAGZThreshold.readout_threshold_predecessor` proves the literal
`PaperLib.QueryComplexity.ReadoutComputableInMod 2`
contract for `x ↦ decide (n−1≤weight x)` at query count n−1, for every n≥3.
It uses the imported actual AIS pair-finder and readout composition, not an
assumed threshold algorithm or exact-query classification theorem. The endpoint
and its supporting induction print only the three standard axioms.

## Boundary correction

The proposed condition n≥2 would be false: at n=2 this is OR₂, whose exact
query complexity is two. The AIS bound is max(k,n−k+1), which specializes to
n−1 at k=n−1 only for n≥3. The classification application uses n≥4, so the
corrected boundary does not weaken that application.

## Direct induction

The supporting theorem first computes the predicate `weight x≤1`.
For n=m+2≥3, omit one fixed input coordinate. Apply the actual one-query AIS
pair-finder to the other m+1 bits, padded with m−1 virtual true bits. The
virtual length is 2m. Its readout has the following branches:

- `none`: the virtual input is unbalanced, so the unpadded m+1-bit input has
  weight different from one. Delete the omitted bit and any one further bit.
  The full input has weight at most one precisely when all m retained bits
  are false. Reading those m bits exactly finishes this branch.
- Two distinct real bits: the readout guarantees that they differ. Their
  removal leaves an at-most-one instance true precisely when the remaining
  m bits are all false. Read those m bits exactly.
- A real and a virtual bit: because virtual bits are true, the real bit is
  known false. Delete it and use the induction on the remaining m+1 bits,
  requiring m further queries. This branch is possible only when m−1>0,
  so the smaller instance still has size at least three.
- Two virtual bits, or two equal real coordinates: the readout specification
  is impossible, so these branches have zero support. A padded constant
  continuation satisfies the relational specification vacuously.

Each branch therefore uses at most 1+m=n−1 queries. At n=3 the virtual
branches disappear; the same proof supplies the base case without another
quantum primitive.

Finally complement the input bits. Since weight(!x)=n−weight(x), the
at-most-one predicate becomes exactly THRESHOLD_{n−1}. The vendor's proved
`compNot` transformation retains modulus two and the query count.

The original AIS majority construction and threshold padding appear in
[Ambainis–Iraids–Smotrovs, TQC 2013, §4](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.TQC.2013.263).
The present proof specializes the existing pair-finder directly rather than
formalizing a separate general majority isometry.
