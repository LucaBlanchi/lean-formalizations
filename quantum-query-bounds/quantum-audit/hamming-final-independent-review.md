# Semantic audit of the final Hamming-weight upper bound

Reviewed read-only: `QuantumHammingFinalAdaptiveUpper`,
`QuantumHammingConcreteTransportLimit`, their literal statement definitions,
the coarse/child composition, the counting-to-bent bridge and the manuscript's
explicit separation paragraph. No Lean compilation or proof-source edit was
performed during this review.

The reviewer authored the transport backend. The review of the final
algorithmic assembly is separate from its author; the rereading of
ConcreteTransportLimit is not an independently reimplemented transport proof.
An additional reader should inspect that part for independent authorship.

## Findings

No concrete semantic defect was found in the final endpoint. It produces
actual finite query programs with all-input error bounds, rather than
assuming a counting algorithm or merely bounding a formal relaxation.

### Quantifiers and uniformity

The final order is epsilon, then delta=epsilon/10, recovery repetitions J
and alpha, packet factor L, and preparation depth m; only then a common
eventual dimension threshold and the algorithm for that dimension. The
coarse output label and unknown input occur later. In ConcreteTransportLimit,
the initial-jet constant is uniform before alpha, width, dimension and bias;
L=4+sqrt(2*A/ew) depends only on alpha and the desired error, and the remaining
logarithmic term tends to zero uniformly in the stored label. No L(n),
input-dependent asymptotic constant or per-label dimension threshold is used.

### Actual query and error model

`ReadoutAlgorithm n 2 W Nat T` has a unit initial state, a sequence of
input-independent unitaries, the ordinary modulus-two bit oracle and a final
basis readout. Its program witness is outside the `forall x` error assertion.
The error is the literal sum of wrong-output Born masses, for every input;
it is neither average error nor a postselected conditional probability.
The counting-to-bent conversion postprocesses the count at no new queries
and embeds the same full error bound into the manuscript's actual
`quantumError` feasible set. Gate complexity is unrestricted, as in the
query model; this is not a claim about an efficient classical implementation
of the gates or an executable numerical algorithm.

The finite coarse/child bind retains the coarse label in an orthogonal
history. Every label, including a bad-estimator label, receives an actual
finite child program padded to a common cap. A small known D selects the
walk child and a large known D selects the skip child; the Good event is only
used in the success proof. No branch tests the true input's bias or erases a
failure branch. All-input normalization bounds the error on bad labels by
one, giving coarse failure plus child error. The final error bound is
9*delta^2+2*delta <= epsilon for epsilon in (0,1/2).

### Nonvacuity and analytic scope

The eventual filter is the ordinary proper atTop filter on natural
numbers. For each input, the actual coarse readout has Good mass at least
1-delta>0; the conditional child assertions therefore are not used to avoid
all real inputs. The union of skip and walk branches covers every stored
label. Although the transport API allows alpha=1 (where its small-D guard
can become empty), the final construction chooses
alpha=(1/(4*recoveryCost J))^2 with recoveryCost J>=3, hence alpha<1.
That benign boundary case does not make the final theorem vacuous.

The concrete profile is the actual nonzero C-infinity bump with exact
known-grid discrete normalization, not an analytic compactly supported
function. The real bias appears in the ideal packet and its coordinates
only for analysis. Program parameters use the stored estimate. The
physical walk is the already implemented WZ variant; the proof does not
assume that the source's partial compression is globally unitary.
All local-error, weighted summation and schedule-clearance premises are
discharged before the final API is applied. In particular the integral
endpoint is p-T-2, not p-T, and the half-width eff=ell/2 is retained.

### Correspondence with the paper

The output is a fixed-error upper bound at
ceil(n/2+C_epsilon*n^(1/3)+B_epsilon), eventually in n, for every fixed
0<epsilon<1/2. This suffices for the paper's cited consequence at every
fixed sufficiently small error; the additive constant is harmless in the
stated asymptotic order. The existing checked rounding comparison places
every such budget below floor(n/2+n^(5/12)) eventually. Applying the upper
bound separately for each fixed error yields error tending to zero there;
no uniform rate of C_epsilon as epsilon tends to zero is needed.
The postprocessed Boolean function is precisely choose(weight,2) mod 2.
The adaptive bound holds for every dimension and therefore for the even
subsequence used by the bent/parallel lower bound.

Scope should be described as the fixed-error Hamming-weight upper bound
needed for the adaptive half of this separation. It is not a formalization
of every theorem or all quantitative parameter ranges in DHLLMSW26, and
several details use a proved variant of the source's argument.

## Documentation to update during release integration

The previous external-input descriptions are stale after this endpoint:

- `QuantumHammingAsymptotic` still calls the bound an external hypothesis
  and says the providing algorithm is not proved there. The bridge remains
  correctly conditional as an isolated lemma, but the development now
  supplies its premise unconditionally.
- The current manuscript source has external-Hamming text in its metadata,
  opening formalization note and final formalization paragraph (lines
  6, 16 and 129 at this review).
- The release inventory, correspondence and earlier handovers still mark
  A7 partial. They should change only after the parent integrates the final
  source graph and verifies the reproducible archive. Historical audit
  checkpoints should remain explicitly historical rather than being read
  as the latest status.

These are presentation/scope updates, not mathematical gaps. No proof
source was changed by this review.
