# Hamming-weight upper bound: source and formal-statement correspondence

## Sources actually inspected

- DHLLMSW26, [arXiv:2611.09809v1](https://arxiv.org/abs/2611.09809v1), submitted 6 November 2026. Inspected the arXiv HTML and downloaded the original TeX source, including `upper.tex`, `prelim.tex`, and the quantum-walk part of `appendix.tex`.
- Source archive SHA256: `ab2cc613b41e77e3171ee188f461036f1cecb6d5057b084e1766d0ef83922e95`.
- `upper.tex` SHA256: `80105f004f6206cbfe3e521cf49a5efb35f98d6c3ec2620b8ab367952fe6cee0`.
- Downloaded the [Lean archive linked by the authors](https://drive.google.com/file/d/1YByxN8GeiwrGXNzsDj_wpVjKhYLUqT8q/view). SHA256: `45c42413fe2d075224938ce57b7f5d4f64fc0de9d43154ba44816a4926f75031`. Inspected its file list, README and `QGap/Headline.lean`; did not execute it.
- Inspected public `PaperLib` sources at `google-deepmind/formal-papers`, commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`: `QuantumQuery/PhaseEstimation.lean`, `QuantumQuery/Grover.lean`, `QuantumQuery/ExpectedGroverSearch.lean`, and `QueryComplexity/ExactAmplification.lean`. The supplement records its counting/recovery ports separately below and in the provenance records.

## Exact cited statement and use

The direct upper statement is Theorem 1.1, proved as Theorem 4.1: for every fixed positive error, exact Hamming weight is recovered on every input using n/2+Cε n^(1/3)+Bε queries. Theorem 1.4 combines this upper bound with a lower bound at sufficiently small fixed error. The manuscript's citation is therefore valid; 1.1/4.1 is the narrower reference for the upper input. The source caps the number of queries even on failed branches.

The matching-walk proof uses approximate counting, coherent matching insertion, packet preparation, a discrete/continuous comparison and residual sparse recovery. Its original Lean archive explicitly excludes Section 4/Theorem 1.1 and formalizes lower bounds only. In particular, its Hamming-weight headline is the lower-bound half of Theorem 1.4.

## Formal endpoints

The proof constructs the Hamming-weight algorithm rather than assuming it
as an external input. In namespace `AiMath.Quantum.Hamming`,
`hamming_count_fixed_error_cubeRoot` constructs actual finite
`ReadoutAlgorithm n 2 W Nat T` programs at every fixed error in (0,1/2),
eventually in n. The query count is at most
ceil(n/2+C_epsilon*n^(1/3)+B_epsilon), and wrong-count Born mass is bounded
by epsilon on every input. The output is the literal number of true bits,
not an approximate count or a promised-input substitute.

`symmetricBent_fixed_error_cubeRoot` then proves the actual physical-error
statement `FixedErrorCubeRootUpperBound symmetricBentFunction` with no
hypothesis. The generic lemmas in `QuantumHammingAsymptotic` still have
their general conditional form, but their required input is now discharged
for the manuscript's explicit function. `AiMath.Quantum.symmetricBent_quantumError_tendsto_zero` is the
unconditional rounded-budget vanishing-error endpoint.

The endpoints and their dependencies use only `propext`, `Classical.choice`
and `Quot.sound`. The integrated audit checks 3475 theorems. Reproduction
instructions and exact source hashes are supplied with the archive;
the audit statement here concerns the proof graph and its dependencies.

## Checked dependency map

| Block | Checked evidence |
| --- | --- |
| Operational model | Actual finite modulus-two readout algorithms, coherent bit-query words, measured branch composition and padding preserve Born masses; final readouts embed into the physical query model. |
| Coarse count | `coarse_bias_scale_readout`: actual phase-estimation/counting execution, measured law, amplification and a cube-root query cap; the final coarse failure mass follows from the actual normalized state. |
| Residual recovery | `exact_count_readout_fixed`, `matching_cleanup_after_readout`: capped Grover recovery, count reconstruction and actual readout composition. Promises restrict correctness, never program construction or the query cap. |
| Matching step | Actual canonical finite matchings, weighted double counting, Lambda normalization, signed predecessor isometry, input-independent completion, and one-query radial columns. |
| Packet preparation | `uniform_prepared_walk`: estimated transitions, actual amplitude amplification, fresh coherent flags, target erasure and known coin rotation. The amplification depth precedes dimension and every coarse label. |
| Packet transport | `matchingRealWalk_transport_error`, `eventual_concreteTransportDefect`: finite physical sampling, explicit characteristic flow, support and boundary clearance, derivative/Taylor estimates, hybrid summation and a uniform packet-scale choice. No local or global defect bound is an input to the final limit theorem. |
| Concrete child | `uniform_packetWidth_walk_child`: all local packet-control fields are derived from known geometry and the good-estimator event. The final theorem supplies its remaining transport estimate from the proved limit. |
| Final assembly | `coarse_concrete_children_count`, `hamming_count_fixed_error_cubeRoot`: actual coarse readout selects a known skip/walk child, common-cap padding includes its extra ceiling, and the total resource bound is combined before maximizing over the stored estimate. |
| Explicit separation | `symmetricBent_fixed_error_cubeRoot`, followed by the existing rounding and vanishing-error lemmas. |

## Relation to the source proof

The construction follows the source's coarse-count, matching-walk and
cleanup strategy, but the operational realization and several estimates
are not literal transcriptions. In particular, the source's displayed
partial compression of the sampler is not a global unitary on the whole
matching workspace. The formal proof instead constructs the actual
input-independent signed predecessor isometry and a fixed unitary
completion, then realizes the ordinary bit oracle on the enlarged space.
The implemented real walk is the one-query WZ variant. Both radial columns
and the match with the analytic real stencil are proved. The true-input
radial embedding is only an analysis map; it is never used as a free gate.

Preparation uses estimated rather than true bias in every implemented
rotation. A fresh reversible flag records the complete acceptance
predicate in each round; older flags prevent reentry into the all-pass
component. The actual walk is always executed, including failed histories.
There is no intermediate reset or postselection. The coherent target-size
label is erased by a known reversible matching-cardinality computation
before the walk. The count readout is obtained from the concrete port
matching decoder, without applying an unknown-input inverse embedding.

The analytic proof uses the explicit inverse of
sqrt(delta*(delta+d)); it does not assume a general PDE existence theorem.
Finite boundary clearance is part of the proved parameter geometry. The
balanced d=0 case is included by the actual real coefficients on the
interior; no identity is extended through the terminal 0/0 convention.
The sampled comparison vector need not have unit norm: bad Born mass is
bounded by distance to a vector with zero bad coordinates.

For fixed epsilon, the choice order is delta=epsilon/10, then the cleanup
repetition count J and positive skip margin alpha, then the packet factor
L and size-independent amplification depth m, then a common dimension
threshold. These choices precede every coarse label. The preparation,
coin and transport norm errors are each at most delta; cleanup contributes
8^(-J)<=delta and coarse failure contributes delta. Hence the final error
is at most 9*delta^2+2*delta<=epsilon. All branch caps are retained even
when the coarse estimate is bad or the packet preparation fails.

## Source reuse and scope

The original authors' linked lower-bound Lean archive was inspected, not
executed or treated as a proof of their upper theorem. The initial reuse
search described above found relevant Grover and phase-estimation
infrastructure, not a ready-made matching-walk upper bound. The supplement ports the actual counting/recovery components and proved the
source-specific matching and transport work here. Exact pins, retained
licenses and compatibility edits belong to the supplement's provenance
records; inspection alone is not counted as formal evidence.

This proves the mathematical A7 endpoint needed by the
manuscript, not a claim that every external source argument, its optimal
constants, bibliographic priority, or every sentence of the paper has been
formalized. See `hamming-final-assembly.md` for the final semantic audit map
and its physical-model boundaries.
