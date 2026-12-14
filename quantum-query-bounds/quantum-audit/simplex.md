# Explicit simplex measurement and the exact bent error

The new chain formalizes the simplex measurement in the one-missing-character
proposition without assuming a measurement/classification theorem.

For a regular simplex φ, split the input labels into two nonempty classes A,B,
write a=|A|, b=|B|, N=a+b, s=Σ_A φ=−Σ_B φ and d=ab/(N−1). Define

```
Q_A = ((N−1)/N) Σ_{x∈A} (φ_x−s/a)(φ_x−s/a)ᵀ,
Q_B = ((N−1)/N) Σ_{x∈B} (φ_x+s/b)(φ_x+s/b)ᵀ,
L   = ssᵀ/d,
W   = ((N−1)/N) Σ_x φ_xφ_xᵀ.
```

Finite centering identities prove Q_A+Q_B+L=W. All three terms are positive.
For the actual interrogation simplex, W is the concrete orthogonal cutoff
projection P; this identity is proved from its columns, not assumed as a
spectral factorization. Therefore

```
E = Q_A + pL + (I−W)/2,
I−E = Q_B + (1−p)L + (I−W)/2
```

are genuine positive effects for 0≤p≤1. Direct Gram calculations evaluate
their Born probabilities. Choosing

```
p = [b/(a(N−1))] / [b/(a(N−1)) + a/(b(N−1))]
```

gives the same error ab/[(N−1)(a²+b²)] on every input. The full-parity phases
used to identify the simplex leave every quadratic Born probability unchanged.
The real effect is converted to a complex complete instrument and then to an
actual simultaneous bit-query algorithm with arbitrary finite workspace.

## Final declarations

* `QuantumQuerySimplexParallel.parallelError_simplex_upper`: literal physical
  parallel error at q=n−1 for each nonempty proper class partition.
* `QuantumQueryBentParallelExact.parallelError_bent_upper_one_missing`:
  the flat empty Fourier coefficient forces the class balance giving upper
  error 1/[2(N+1)].
* `QuantumQueryBentParallelExact.parallelError_bent_exact_one_missing`:
  combining that explicit algorithm with the proved lower bound gives exact
  error 1/[2(N+1)] for every bent truth table and n>0.
* `parallelError_symmetricBent_exact_one_missing`: specialization to the
  manuscript's explicit symmetric bent function for positive even n.

The chain uses the actual infimum over parallel bit-query algorithms.
No optimizing algorithm is presumed for the lower bound. The upper bound
comes from the explicit POVM and physical query-state construction.
Transitive axiom checks contain only propext, Classical.choice and Quot.sound.

This closes the bent half of the proposition. The unrestricted maximum is
proved separately in QuantumQueryOneMissingMaximum, using the constructive
classification in QuantumAGZClassification and the exact singleton/cosingleton
optima. No AGZ theorem is postulated.
