# Query-model / Boolean-cube correspondence

Owned modules: `QuantumCube`, `QuantumCubeBasis`, `QuantumCubePairing`,
`QuantumCubeProjection`, `QuantumQuery`, `QuantumQueryBit`,
`QuantumQueryCompression`, `QuantumQueryRestriction`, `QuantumQueryInterrogation`,
`QuantumQueryComplexRestriction`, `QuantumQueryCompressionPrincipal`,
`QuantumQueryPhysical`, `QuantumQueryPhysicalMeasurement`, `QuantumQueryPOVM`,
`QuantumQueryTargets`, `QuantumQueryErrorCompression`, `QuantumQueryPrincipalNorm`.

## Exact definitions

- `Cube n = Fin n → Bool` is the full n-bit sample/input space.
- `walsh S x` is the real product of coordinate signs for precisely the
  coordinates in finite subset `S`; the normalization is counting measure.
- `fourier` divides the character inner product by `2^n`.
- `fourierSpace n q` is the **complex** span of these characters with `|S|≤q`.
- `PhaseCircuit` begins with an input-independent amplitude vector. A `mix`
  applies any fixed complex matrix. A `query` multiplies each workspace
  coordinate by either one or a single input sign, indexed by an explicit
  `Option (Fin n)` function. Thus input dependence enters only through actual
  oracle calls. Allowing arbitrary fixed matrices enlarges the class and does
  not compromise the lower-degree theorem.
- `acceptance W ψ x` is the sum of squared moduli after a fixed linear
  measurement operator W. For a physical effect G this is the usual
  probability once W is a square root of G; positivity/normalization is not
  silently part of the definition.

**Trust boundary.** `BitCircuit` and `PhaseCircuit` are supersets useful for
lower-degree bounds. They are NOT definitions of the physical optimal error
`e_q`: permitting arbitrary fixed linear maps with only final normalization
could admit SOS relaxations. Physical targets require unitary interleavings,
a normalized initial state, the canonical index/answer oracle, and actual POVM
effects. An upper-bound construction is not complete until it satisfies these
physical constraints.

## Manuscript claims / proof status

- Counting-measure Walsh orthogonality and the exact normalized character
  Fourier coefficient: proved in `QuantumCube.lean`.
- Oracle multiplication increases degree by at most one; fixed interleaving
  matrices preserve it: `QuantumQuery.lean` (compiled).
- The computational-basis bit oracle is handled directly as a half-sum plus
  one phase times a half-difference. `BitCircuit.lowDegree` and
  `BitCircuit.acceptance_sos` compile, without assuming the Fourier degree
  statement as a hypothesis.
- `QuantumCubeBasis` proves Walsh linear independence and the exact dimension
  of the retained real character span (compiled).
- `QuantumCubeProjection` proves the explicitly defined projection is
  idempotent and symmetric and has diagonal `|B|/2^n`, both as a linear map
  and as the named finite matrix `cutoffMatrix` (compiled).
- `QuantumQueryCompression` derives the SOS restriction mass from individual
  amplitude restriction bounds and then the compression lower bound from
  pointwise accepting/rejecting errors. The final `BitCircuit.compression` wrapper also compiles.
- `QuantumQueryRestriction.projection_restriction_energy` proves the real
  principal-quadratic-form bridge (compiled).
- `QuantumQueryComplexRestriction.cutoff_complex_restriction` proves that
  every actual complex low-degree amplitude satisfies the restriction bound
  from that principal quadratic bound (compiled): the real cutoff matrix fixes
  the complex span, then real and imaginary parts are handled separately.
- `QuantumQueryInterrogation` explicitly schedules each subset once and pads
  with inactive oracle queries. The schedule product, actual phase-circuit
  induction and final character amplitudes compile. A normalized uniform initial
  state and unitary Walsh transformation still need integration; no complete
  physical interrogation upper bound is claimed.
- Induction on circuits gives low-degree final amplitudes and the accepting
  SOS representation. These are model-derived statements, rather than a
  theorem which assumes the amplitude representation itself.
- `translationPairing` is the explicit finite equivalence needed to justify
  pairing x and x XOR z in the random autocorrelation argument. It twists
  the representative by z according to a distinguished nonzero bit.

## Physical model and optimization targets

The following modules are compiled:

- `QuantumQueryPhysical`: canonical workspace `Fin m × (Option (Fin n) × Bool)`;
  the bit oracle is an explicitly proved permutation of the answer register.
  Every physical circuit starts normalized and every interleaving satisfies
  `Uᴴ U = I`. The full circuit preserves total Born mass. Its forgetful map to
  the broad `BitCircuit` is used only for the degree theorem.
- `QuantumQueryPhysicalMeasurement`: arbitrary measurement Born mass is its
  Gram quadratic form; a complete binary instrument has output masses summing
  to one and each in `[0,1]` on normalized physical states.
- `QuantumQueryPOVM`: **every** complex effect E with E and I−E positive
  semidefinite admits a binary-instrument factorization with exactly the same
  probabilities on every complex state. The proof uses Mathlib's verified
  C*-algebra Gram factorization. No square-root theorem is postulated.
- `QuantumQueryTargets`: `quantumFeasibleErrors` quantifies over finite
  ancillary registers, actual unitary circuits using r≤q queries, complete
  instruments and the pointwise worst-input error. `quantumError` is its
  infimum, `worstQuantumError` the supremum over total Boolean functions,
  `quantumThreshold` the budget infimum. A genuine zero-query constant-output
  algorithm proves feasibility; `0≤quantumError≤1` is proved. These definitions
  do not replace circuits by a Fourier/SOS relaxation.

`QuantumQueryErrorCompression` connects the principal quadratic bound to the
optimal physical error, handling r≤q by monotonicity of the Fourier span
(compiled). `QuantumQueryPrincipalNorm.quantumError_compression_norm` closes
the full literal compression lemma: it takes the actual Euclidean operator norm
of the principal submatrix, derives its supported quadratic bound, transfers
to actual complex amplitudes/circuits and the optimal physical error. It is
compiled with only the standard logical axioms.

## Completed physical interrogation upper bound

The following additional modules compile with the standard logical axioms:

- `QuantumQueryPhysicalPhase` and `QuantumQueryPhysicalInterrogation` realize
  any phase schedule using controlled index preparation, a canonical bit
  query and uncomputation, with exactly the same number of oracle calls.
- `QuantumQueryUniformStates` constructs and normalizes the actual uniform
  retained-subset initial state, and proves its queried Walsh phases.
- `QuantumQueryWalshTransform`, `QuantumQueryEncodedWalsh` and
  `QuantumQueryAncillaUnitary` prove the final normalized Walsh transformation
  is unitary and is applied as an actual physical interleaving.
- `QuantumQueryProjectionState` and `QuantumQueryNormalizedProjection` prove
  every output amplitude equals the stated `P e_x / sqrt(alpha)`, with clean
  index and minus-answer registers. No final-state hypothesis is assumed.
- `QuantumQueryRealPOVM`, `QuantumQueryInstrumentReindex` and
  `QuantumQueryAncillaInstrument` transfer arbitrary real PSD effects to valid
  complex physical instruments, with exact probabilities after relabeling
  and tensoring with the unobserved index/answer registers.
- `QuantumQueryProjectionMeasurement` derives a bound on actual optimal
  physical query error from the explicit projection-column quadratic error.
- `QuantumQueryInterrogationUpper` instantiates the §2 measurement, giving
  `quantumError n q f ≤ (1-alpha)/(2*alpha)` for every f.
- `QuantumQueryFairCoin` constructs an actual zero-query fair-coin instrument,
  derives `quantumError≤1/2` and the §1 `quantumError≤1-alpha` for all budgets,
  and proves `quantumError n n f=0` at full input recovery.

These are **unrestricted physical query** statements. The phase-query schedule
is fixed, but no equality with a separately formalized one-batch optimum is
claimed merely from the unrestricted circuit construction.

## Literal parallel model and complete Theorem 2

All of these modules are compiled, with their theorem dependencies restricted
to the three standard logical axioms:

- `QuantumQueryBatchCharacters` / `BatchGrouping`: the actual q index/answer
  words contribute exactly their odd-multiplicity Walsh frequency (cardinality
  at most q). Grouping arbitrary initial amplitudes by this frequency derives
  orthogonal coefficient vectors and partitions the initial Born mass.
- `QuantumQueryBatchHadamard` / `BatchOracle`: the full q-answer Hadamard is
  proved unitary. Conjugation converts the literal simultaneous bit-XOR batch
  to the frequency-phase diagonal on the entire workspace. An explicit action
  formula verifies that the bit oracle was not defined by assuming this result.
- `QuantumQueryBatchEquivalence` / `BatchTargets`: both initial states and
  arbitrary complete binary instruments are transported in both directions,
  preserving every input's two probabilities. The actual worst-input and
  uniform-input feasible-error sets agree between the two bases. Parallel
  optima are defined from the literal bit-batch sets.
- `QuantumQueryBatchCanonicalization`: the derived orthogonal vectors and the
  root's proved normalized-column/POVM lemmas give a real canonical measurement
  with exactly the original bit batch's zero-output probabilities.
- `QuantumQueryBatchCode` / `BatchRealization`: conversely, every canonical
  weighted character state and valid real binary effect is realized by a
  literal bit batch, via an explicit injective query code, isometric inclusion,
  PSD effect extension and the proved phase-to-bit transformation.
- `QuantumQueryBatchAverage` / `BatchHighProbability`: canonical errors equal
  actual uniform-input errors; infima are handled without an assumed optimizer.
  The bad physical-error event is contained in the already bounded bad
  canonical event.
- `QuantumQueryBatchUpperTransfer` / `BatchUpperEffect` / `BatchUpper`: uniform
  canonical weights, the retained Walsh isometry and the actual interrogation
  measurement give the finite physical parallel upper bound, plus a fair coin.
- `QuantumQueryTheorem2Bounds` / `Theorem2Probability` / `Theorem2Maximum`:
  the finite upper bound, almost-every-function relative asymptotic for both
  errors, and deterministic worst-function asymptotic are all established.
  A good function is obtained from failure probability below one; no maximizing
  function or minimizing algorithm is postulated.

Final entry points (in `AiMath.Quantum`):

```
theorem2_parallel_upper
theorem2_worst_parallel_asymptotic
theorem2_almost_all_parallel_asymptotic
badParallelRelativeError_probability_tendsto
parallelRelativeDefect_tendsto
```

The first three use the paper's binomial-tail notation literally. Sequence
hypotheses are **eventual** q(n)<n and gamma(n)→0; no impossible all-n condition
at n=0 is imposed. The last two also provide an explicit deterministic
shrinking relative window in which both optimal errors lie with probability
tending to one. Theorem 2's displayed main statements are complete in this
block, subject to the final integrated source-correspondence/axiom audit.

## Remaining model work

- The parity geometry for Theorem 1 is proved in
  `QuantumQueryParityGeometry`, `WalshSubsetProjection`, `ParityProjection`,
  `ParityFrame` and `ParityFrameGeometry`. These construct the even-parity half,
  select one of each complementary double-retained frequency pair and give an
  explicit frame U with UᵀU=I, UUᵀ=B, P[H]=(I+B)/2, row norm squared 2α−1
  and |H|=2ⁿ/2. `QuantumQueryParityCompression` transfers every supported
  quadratic frame bound to the physical query-error compression bound;
  `QuantumQueryParityCompressionRatio.quantumError_parity_quarter` gives
  (1−η)/(4+2η) from a patch of at least one quarter of the cube. All these
  modules kernel-check with standard axioms only. The complete MSS theorem
  is now proved from source in the vendor modules and consumed by
  `QuantumQueryParityMSS.worstQuantumError_parity_lower`: for n>0,
  q≥floor(n/2) and η=(1/√2+√(2α−1))²<1, the actual worst-function unrestricted
  error is at least (1−η)/(4+2η). The frame partition is no longer an assumed
  input. This finite endpoint has only the three standard axioms; the CLT
  passage to the fixed-error threshold is tracked by the probability block.
  The physical degree theorem, compression lemma, interrogation upper bound
  and exact full recovery are already closed.
- `QuantumQueryRealIsometry`, `BatchPadding` and `BatchMonotonicity` prove
  monotonicity of actual parallel average, pointwise and worst-function errors
  in the query budget. This uses canonical zero padding, valid POVM extension
  and realization in the literal simultaneous bit-query model.
- The singleton lower half of the one-missing-character proposition is now
  proved in `QuantumQuerySingletonMissingCharacter`: every actual (n−1)-query
  algorithm has singleton error at least 1/(1+(2ⁿ−1)²). This follows from the
  already proved compression bound with a singleton patch and the exact
  cutoff cardinality. `QuantumQuerySingleton` proves the supported quadratic
  identity for arbitrary matrices, reusable for the SOS cone.
- `QuantumQuerySimplexKernel` and `QuantumQuerySimplexStates` identify the
  actual n−1-query interrogation output with the rank-one-complement
  projection column, after an unobservable full-parity phase.
  `QuantumQuerySimplexGram.simplexColumn_gram` proves its exact regular-simplex
  Gram matrix. `QuantumQuerySimplexClasses` proves the class-sum inner
  products and squared norm ab/(N−1) directly from this Gram matrix.
  `QuantumQuerySimplexClassDecomposition` gives the zero total sum,
  complementary class sums and centered differences perpendicular to the
  common line. `QuantumQuerySimplexClassError` proves the balancing probability
  is in [0,1] and both scalar errors equal ab/((N−1)(a²+b²)).
  `QuantumQueryParallelProjectionMeasurement.parallelError_le_projection_measurement`
  transfers any valid input-space effect and pointwise bound on normalized
  projection columns to the literal physical parallel model: the effect is
  compressed through the retained Walsh isometry, then realized by an actual
  bit batch. This transfer assumes no optimizer and no special effect form.
  The geometric/scalar components alone are not counted as the completed
  simplex POVM until the measurement block supplies that construction.
- The bent lower half of the parallel one-missing-character formula is
  proved by `QuantumQueryBentParallelLower.parallelError_bent_lower` for every
  flat Boolean function and every q<n. The proof derives the actual class-card
  identity a²+b²=N(N+1)/2 from the empty Fourier coefficient, the class-vector
  mass N/4 from all flat coefficients and unit weights, and both measurement
  bounds from PSD Gram factorization and finite-sum Cauchy. It then uses the
  proved complex physical-bit-batch canonicalization. The explicit symmetric
  bent specialization is `parallelError_symmetricBent_one_missing_lower`.
- The simplex measurement, exact bent parallel value, exact singleton and
  cosingleton optima, and the unrestricted one-missing-character maximum are
  now proved. The constructive AGZ upper classification is derived with
  genuine modulus-two readout algorithms; it is not an unproved axiom.
  The actual model inclusions preserve both outcome probabilities and the
  optimization order. The adaptive Hamming-weight algorithm used by the bent
  separation remains external.
- All external mathematical inputs must be proved or explicitly remain open;
  none may be added as an axiom. Priority/originality are outside Lean.

Numerical optima use infima. Every upper bound above constructs an actual
feasible algorithm; all lower bounds quantify every algorithm. No conclusion
is justified by assuming optimizer attainment.
