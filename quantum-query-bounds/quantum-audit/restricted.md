# Restricted invertibility input: independent audit and formal plan

Primary source: Spielman–Srivastava, *An Elementary Proof of the Restricted
Invertibility Theorem*, [arXiv:0911.1114v4](https://arxiv.org/abs/0911.1114v4),
Theorem 2 and its barrier argument. Read directly on 2026-12-12.

## The specialization needed by Quantum

Let R be a real symmetric idempotent N×N matrix with constant diagonal γ.
For Nγ≥4, we need a subset A with

```
card(A) ≥ floor(Nγ/4),
R[A] − (γ/4)I positive semidefinite.
```

The cited theorem applies to L=R and the coordinate frame, with parameter
1/2. Squared Frobenius mass is Tr(R)=Nγ, and the nonzero projection has
operator norm one. The selected column Gram matrix is exactly R[A].
The specialization is mathematically valid; no counterexample was found.
This citation is not itself a Lean proof.

## Verified proof used in the supplement

A public proof in `google-deepmind/formal-papers`, pinned at
`6fbdced1be1cb1154052f19f5ca64052e32dc819`, provides the finite spectral
Gram-arrowhead extension and exact inverse-potential update. Its public
restricted-invertibility theorem has a conservative size constant 1/32;
that theorem alone is insufficient for our manuscript's constants.
The original source, Apache-2.0 license, citation and provenance are retained
under `third-party/formal-papers/`. The source compiles unmodified locally.

The local proof sharpens its schedule. For a unit Bessel family indexed by
d coordinates with Bessel bound B, set δ=B/d, b_t=1/2−tδ and maintain

```
Ψ_b = Σ_r (λ_r−b)⁻¹ ≤ t/b.
```

At the next barrier b'=b−δ, put μ_r=λ_r−b', Ψ'=Σμ_r⁻¹,
Δ=Ψ_b−Ψ' and L=(t+1)/b'−Ψ'. Bessel estimates bound the sum of

```
score_j = 1 + Σ_r |y_jr|²/μ_r² + L Σ_r |y_jr|²/μ_r
```

by dL(1−b'). The decisive scalar inequality is proved in
`restricted_sharp_score_scalar`, with b+δt=1/2 and Ψ'+Δ≤t/b.
Finite averaging chooses an actual j. Its score bound makes the new Schur
complement positive and the updated potential at most (t+1)/b'.
The positive shifted Gram matrix forces j to be a new coordinate.
The induction continues through floor(d/(4B)), since every barrier stays
at least 1/4. No selection, existence or restricted-invertibility oracle
is postulated.

## Kernel-checked declarations

* `QuantumRestrictedExternal`: original spectral/Gram-arrowhead proof.
* `QuantumRestrictedSharpScore.restricted_sharp_score_scalar`: exact scalar schedule estimate.
* `QuantumRestrictedSharpBessel.restricted_sharp_barrier_score_le`: genuine Bessel score sum.
* `QuantumRestrictedSharpStep.restricted_sharp_step`: actual finite candidate selection.
* `QuantumRestrictedSharpInduction.restricted_sharp_induction`: injective selection induction.
* `QuantumRestrictedSharp.restricted_sharp_bessel`: subset of size floor(d/(4B)), Riesz lower bound 1/4.

These compile with `autoImplicit=false`. Their transitive axiom checks contain
only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` or custom axiom.

## Projection and application bridges — verified

`QuantumRestrictedProjection.restricted_projection_principal` applies to any
finite real symmetric idempotent R with positive constant diagonal γ. It
constructs σ with card≥floor(Nγ/4) and, for every real vector a supported on σ,

```
(γ/4) Σ a_i² ≤ aᵀRa.
```

The Bessel family is the literal normalized projection columns Re_i/√γ.
Unit column norms and Bessel constant 1/γ are proved from projection algebra;
these are not hypotheses added to the application.

`QuantumRestrictedTail.worstQuantumError_ge_binomialTail_sq` gives the
manuscript's γ²/32 lower bound for the actual `worstQuantumError` definition,
with γ the literal binomial tail. It discharges the Fourier projection,
complement, supported compression, floor constants, physical circuit model,
ancillas, infimum over algorithms and supremum over Boolean functions. The
small Nγ<4 case uses an actual singleton, without integer-rank shortcuts;
γ=0 follows from nonnegativity.

`QuantumRestrictedSOSTail.quantum_sos_lower_binomialTail` proves the same
finite bound for the actual Fourier SOS cone and `worstSOSError`. It uses
`fourier_complexSOS_iff` and finite restriction/compression, with no signing
assumption and no Gram–Schmidt Walk needed for this lower bound.

All bridge and final declarations compile with `autoImplicit=false` and
have exactly the standard three transitive axioms.

Earlier authored resolvent/Schur modules are fallback exploration, not
necessary dependencies of this verified proof and need not be packaged.
