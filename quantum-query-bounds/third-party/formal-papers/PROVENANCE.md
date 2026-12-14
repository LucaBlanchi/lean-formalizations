# Formal Papers proof sources

Repository: https://github.com/google-deepmind/formal-papers
Revision: `6fbdced1be1cb1154052f19f5ca64052e32dc819`
Source path: `PaperLib/LinearAlgebra/Matrix/RestrictedInvertibility.lean`
Git blob: `4ae4a216ccc0867de2a5e690fa57b660c4d86813`
License: Apache-2.0; complete LICENSE and upstream CITATION.cff retained here.
Upstream toolchain: Lean v4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Local toolchain remains Lean v4.35.0-rc2 with the existing locked Mathlib.

The original snapshot is `RestrictedInvertibility.original.lean.txt`.
The working relocated/ported source is `../../AiMath/QuantumRestrictedExternal.lean`.
Only this single upstream module is imported; it depends solely on Mathlib.Analysis.Matrix.PosDef.
No TauCeti or other upstream-project dependencies are required by this file.

Important scope: its public theorem has subset coefficient 1/32 and Riesz coefficient 1/4.
It does not alone establish the stronger subset size used in the Quantum manuscript.
The relocated source is byte-identical to the original and compiles unmodified on the local
toolchain. Its main Bessel theorem and flexible Gram-extension helper depend only on
`propext`, `Classical.choice`, and `Quot.sound` (checked using `#print axioms`).

The authored `QuantumRestrictedSharp{Score,Bessel,Step,Induction}.lean` and
`QuantumRestrictedSharp.lean` sharpen the barrier schedule to δ=B/d and maintain
Ψ_b≤t/b, selecting floor(d/(4B)) vectors with Riesz lower bound 1/4. The upstream
Gram-arrowhead extension is reused with full attribution; no upstream project or
Mathlib/toolchain upgrade is required. Each new declaration is independently kernel
checked with the same standard three axioms.


## MSS frame partition input

The same repository/revision also supplies the actual MSS partition proof.
Its reachable port is AiMath/QuantumMSSVendor, together with selected TauCeti
sources at revision d91980bdc255e6e50506be147ad9bcb88eb9fcc0.
Both original licenses and source notices are retained. The source extraction,
compatibility changes, original/current source fingerprints and exact reachable
module list are recorded in quantum-audit/mss.md, mss-port.diff,
mss-port-changes.json and mss-toposort.json. The actual endpoint and the Quantum
frame wrapper compile under the unchanged local pins and their transitive
axiom audits permit only Lean's three standard logical axioms.
