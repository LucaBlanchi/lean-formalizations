# MSS partition input: imported proof audit

The manuscript uses the Marcus–Spielman–Srivastava Parseval-frame partition
bound, Corollary 1.5 of the 2015 paper, with two cells and coefficient
`(1/sqrt(2)+sqrt(theta))^2`.

The pinned Formal Papers source provides this in
`PaperLib.Analysis.Matrix.SpectralPartition.MultiwayPartition`, as
`Matrix.marcusSpielmanSrivastava_isotropic_partition`. The larger
`KadisonSingerPartition` module is unnecessary: its two-cell theorem is a
short specialization of this endpoint, while its iterated-partition and
functional-calculus material is irrelevant here.

The original endpoint import closure has 169 PaperLib/TauCeti modules and
51,841 source lines. Extracting only OuterProductSums in SpectralPartition.Basic,
the actual MSS proof in MultiwayPartition, and the rank-one determinant lemmas
in JoinSpectrum reduces the current port closure to 110 modules and approximately
30,545 lines. Unused generic zero-block lemmas requiring a newer star-ring class
are omitted from TauCeti.LinearAlgebra.Matrix.PosSemidef. `mss-toposort.json` records its topological ordering.
Original snapshots remain frozen in `third-party/formal-papers/mss-src`.
The two repositories have separate pinned revisions and retained licenses.
Local port copies live under `AiMath/QuantumMSSVendor`; only import prefixes
and explicit compatibility changes are made there. The project keeps its
existing Lean and Mathlib pins.

Status: **all 110 reachable port modules compile** on the unchanged local
Lean/Mathlib pin, including the actual
`Matrix.marcusSpielmanSrivastava_isotropic_partition` proof. No partition oracle,
custom axiom or omitted proof obligation replaces the MSS input. The Quantum row-frame wrapper and its transitive axiom audit also passed,
allowing only propext, Classical.choice and Quot.sound.

Compatibility changes in the retained graph include explicit implicit-variable binders,
old interval-insertion and strong-induction branch names, public-import visibility,
pointwise-negation simplification, and an unused generic star-ring block section
omitted from a broad dependency. `mss-port.diff` and `mss-port-changes.json`
record every difference beyond import-prefix relocation.

The local compatibility lemma `AnalyticAt.isTheta_pow_sub` ports the
corresponding lemma from Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
`Mathlib/Analysis/Analytic/Order.lean`, with an explicit elementary
continuity/norm argument replacing the newer `ContinuousAt.isTheta` helper.
The divided-difference analyticity fact is obtained from the existing
power-series `has_fpower_series_dslope_fslope`, without adding an assumption.

The serial build driver is `mss-build.py`, run from the formal project root.
It topologically compiles only the reachable port closure and stops at the
first failed module. It never substitutes an assumption for a failed proof.
A separate Lean4.36/Mathlibfc4 workspace also compiled the original full169-module
endpoint and checked the same standard axiom set. It is not required by the
supplement. The final supplement preserves the original project pins.

The generic matrix transfer `QuantumMSSGram.selected_rows_dual_gram_bound`
is kernel checked on the current pin: an upper bound on the selected row
Gram quadratic form entails the same bound on the corresponding supported
dual Gram quadratic form. Its proof is a finite Cauchy--Schwarz argument,
with no spectral or restricted-invertibility hypothesis. This will connect
MSS directly to the explicit parity Fourier frame, avoiding a separate
generic projection-to-range factorization.
