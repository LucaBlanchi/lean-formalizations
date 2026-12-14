# Independent correspondence audit of the three headline theorems

Read against the current Typst manuscript and the final Lean declarations on
2026-12-12. This audit checks statement, model and dependency correspondence;
Lean's kernel checks the proofs. No unresolved mismatch was found in the
three headline statements below.

## Theorem 1

Endpoint: `QuantumTailParityThreshold.quantumThreshold_uniform`.

For every fixed real `0 < ε₀ < 1/10`, the statement has exactly the required
quantifier order:

```
∃ a > 0, ∀ sufficiently large n, ∀ ε with 0 < ε ≤ ε₀,
 n/2 + a min(n, sqrt(n log(1/ε))) ≤ M(n,ε)
                                      ≤ n/2 + 2 min(n, sqrt(n log(1/ε))).
```

The large-n cutoff is independent of ε. Neither `log(1/ε)=o(n)` nor a bound
on its growth is assumed; the saturated regime is included. The upper
constant 2 and a positive ε₀-dependent lower constant give the manuscript's
Theta statement. Floors and ceilings are handled before comparison with
the integer threshold.

`quantumThreshold` is literally the least budget at which
`worstQuantumError ≤ ε`, matching the manuscript's definition of M. Errors
are infima over normalized physical unitary bit-oracle circuits with at most
q queries, arbitrary finite ancillary dimension and a complete final binary
instrument. `worstQuantumError` is the supremum over all Boolean truth tables;
the index set is finite, so this is the stated maximum. No optimizing
algorithm is assumed to exist. Upper bounds are supplied by explicit physical
interrogation constructions; lower bounds hold for every feasible circuit.

Critical discharges checked:

* The tail lower bound uses actual normalized projection columns, the sharp
  finite restricted-invertibility selection, compression, and actual inf/sup
  definitions. It is not conditional on restricted invertibility or a subset
  oracle. The constant remains γ²/32, including small rank and γ=0.
* The fixed-error lower bound uses the explicit parity Fourier frame. Its
  column orthogonality, row squared mass θ=2α−1 and factorization of the
  parity projection are proved. The actual MSS theorem, with its sharp
  two-cell coefficient, supplies a set of at least one quarter of the cube.
* The finite-binomial CLT is applied to the literal retained fraction and the
  actual floored budget. The limit is `2 Φ(2c)−1`; Gaussian continuity and
  Φ(0)=1/2 provide a positive c for every ε₀<1/10.
* The final endpoint discharges the assembly's auxiliary fixed-error premise
  and `ε₀ ≤ exp(-1)` condition. No such premise survives in its signature.

The circuit syntax uses the standard finite-dimensional pure-state/unitary
query model; arbitrary POVMs are represented using a proved Gram
factorization. Mixed-state channels and intermediate measurements are not a
separate syntax. Their usual purification/deferred-measurement equivalence
is a modelling convention, not a hypothesis smuggled into the Fourier bound.

## Theorem 2

Endpoints: `theorem2_parallel_upper`,
`theorem2_worst_parallel_asymptotic`, and
`theorem2_almost_all_parallel_asymptotic` in
`QuantumQueryTheorem2Maximum`.

The finite upper bound holds for every natural n,q and the literal binomial
tail; in particular it covers the manuscript's 0≤q≤n range. The asymptotic
requires only eventual q(n)<n and γ(n)→0. No parity restriction, additional
rate condition, bounded κ assumption, or q/n limit survives.

The parallel optimum is the infimum over actual simultaneous bit-query
batches, arbitrary normalized complex initial states, arbitrary finite
ancillas and arbitrary complete final instruments. Inactive query indices
implement the at-most-q convention. Bit and phase batches have exactly the
same feasible-error sets, proved in both directions. Orthogonal frequency
grouping and the real-effect conversion apply to arbitrary complex states
and measurements; the lower bound is not restricted to an artificially real
or uniform-weight algorithm class.

The probability space is the uniform finite set of Boolean truth tables.
The final statement simultaneously controls the relative error of the
optimal uniform-input error and the optimal worst-input error. It establishes
convergence in probability, as the manuscript's “with probability tending
to one” requires. The stronger deterministic shrinking relative window is
also available. Existence of a good truth table supplies the worst-function
lower bound without assuming that any algorithmic infimum is attained.

The temporary finite hypotheses γ≤1/2 and ρ≤1/2 are proved eventually from
γ→0 and the actual autocorrelation threshold. The fourth-moment input uses
γ κ→0 on a high-probability event, which is sufficient for the deterministic
perturbation bound. Thus the original bounded-κ proof presentation has not
introduced a stronger asymptotic assumption.

## Theorem 3

Endpoint: `QuantumTheorem3.quantum_theorem_three`.

The statement is unconditional for all natural n,q, including γ=0. It uses
the actual SOS approximation error: maximum over Boolean f of the infimum
of the uniform approximation error with both p and 1−p in the cone.

`fourier_complexSOS_iff` proves that this real cone is exactly the manuscript's
finite sums of squared moduli of complex low-degree Fourier amplitudes.
The dual PSD test follows from `dual_sos_range_iff_posSemidef`; symmetry of
the actual cutoff projection identifies the transpose with P. Closure,
bipolarity and compactness/attainment of the normalized dual maximum are
proved, rather than supplied as hypotheses. The equality between the actual
max/inf quantity and the attained negative dual mass is a theorem, not a
replacement definition or an assumed exchange of extrema.

The γ²/32 lower bound uses only the actual SOS restriction/compression
argument and the same genuine finite selection as Theorem 1. The upper
bound constructs an actual finite Gram–Schmidt Walk signing law. Column
norm assumptions are discharged from the constant-diagonal projection;
residual second moments are bounded at every coordinate. The proof does
not assume the covariance/signing estimate it needs. The identity-projection
case handles γ=0 separately, and the bound 1/2 follows from the dual test on
constant one. The final statement therefore has exactly the manuscript's
minimum of the two upper bounds.

## Scope

These findings concern the three numbered headline theorems. They do not
by themselves assert that every additional displayed identity, explicit
example, threshold-table formulation or bibliographic attribution in the
manuscript has been formalized. Those remain governed by the separate
claim-to-declaration map and the final transitive axiom audit.
