# Actual adaptive Hamming-weight upper bound

The development endpoint is now checked, not supplied as an external
algorithm hypothesis:

- `AiMath.Quantum.Hamming.hamming_count_fixed_error_cubeRoot`
  in `QuantumHammingFinalAdaptiveUpper.lean` returns actual finite
  `ReadoutAlgorithm n 2 W Nat T` programs, for every fixed error
  epsilon in (0,1/2), eventually in n. Their query count is at most
  ceil(n/2+C_epsilon*n^(1/3)+B_epsilon), and wrong Hamming-weight Born
  mass is at most epsilon for **every** oracle input.
- `AiMath.Quantum.Hamming.symmetricBent_fixed_error_cubeRoot`
  proves the existing literal `FixedErrorCubeRootUpperBound
  symmetricBentFunction`, without hypotheses.

Both endpoints compile with only `propext`, `Classical.choice` and
`Quot.sound`. Neither assumes a counting program, a Hamming-weight upper
bound, a local defect bound, nor the global packet-transport estimate.
The latter is discharged by `eventual_concreteTransportDefect`.

## Quantifier order

For epsilon, choose delta=epsilon/10. Choose J with 8^(-J)<=delta and
alpha=(1/(4*recoveryCost J))^2. Then choose the fixed packet factor L
using the proved global transport limit at norm error delta. The fixed
amplification depth m is obtained from the uniform physical preparation
endpoint for c=alpha/2. All of these precede the common dimension
threshold and all coarse output labels. The threshold is the intersection
of the transport, preparation, geometric and scale eventual assertions.

The intermediate `coarse_concrete_children_count` is a finite program
composition lemma with explicit child programs. Its child-program premise
is discharged in the final theorem by `uniform_packetWidth_walk_child`.
It is not the final upper-bound hypothesis in disguise.

## Operational assembly

1. `coarse_bias_scale_readout` is the actual coarse readout. Its good
   event is abs(estimatedBias-trueBias)<=4*s^2, s=n^(1/3). The complement
   mass bound follows from the actual final-state norm. The identity
   between the sign-sum bias and `radialBias` is proved explicitly.
2. A branch is chosen from the stored label alone. Large known D uses
   `coarse_skip_readout_fixed`; small D uses the actual coherent
   preparation, always-executed real walk and matching cleanup from
   `uniform_packetWidth_walk_child`. The good-estimator predicate is
   never tested by either program.
3. Known child programs are padded to the common ceiling before the
   actual readout bind. This retains caps on failed branches and on bad
   coarse outputs. The resource proof combines preparation, walk and
   cleanup **before** maximizing over D. The extra common ceiling costs
   one query and is included in B_epsilon.
4. Preparation norm error is at most delta, coin norm error at most
   delta and actual transport norm error at most delta. Thus the walk
   child's bad count mass is at most 9*delta^2+delta. The skip child's
   error is at most delta. Coarse failure adds another delta, and
   9*delta^2+2*delta<=epsilon for epsilon in (0,1/2).
5. `symmetricBent_fixed_upper_of_counting` applies zero-query
   postprocessing to the actual count readout. Its formerly conditional
   input is discharged by the unconditional count theorem above.

## Physical scope

The matching real walk is the already implemented one-query WZ variant,
not an assertion that the source's literal partial compression is globally
unitary. All global words are fixed unitaries between ordinary bit queries;
the true-input radial embedding is used only in the error analysis.
Coherent preparation flags and target erasure remain in the actual
workspace until fixed gates handle them. No postselection, unknown-state
reflection, input-dependent free gate or reset has been introduced.

This records a development compilation checkpoint. The release archive,
root entrypoint, site and manuscript were not changed by this agent.
Integrated source builds and archive reproduction remain the parent's
release checks.
