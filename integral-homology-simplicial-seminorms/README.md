# Diagonal extension and zero seminorm in bounded cohomology

This Lean project treats the necessity argument in Theorem B and §§4, 7, 8, 13 and 21 of Luca Blanchi's [Universal Groups, Simplicial Seminorms and Bounded Cohomology](https://hexagonmath.org/abs/2612.09284v2). In §4 the isometric section on full bounded bar cohomology, its compatibility with ordinary exactness, and the extension of marked alternating cocycles are proved for the actual three amalgams. These results have no external hypotheses beyond the injective almost malnormal leaf maps.

**Necessity in Theorem B.** For every finitely presented group, Lean proves finite generation of the first two homology groups in the integral bar model and vanishing of the first seminorm. In all positive degrees it gives a common enumerable abelian presentation and a primitive recursive sequence of rational upper estimates decreasing to the real seminorm of any word in the chosen names. The realization direction remains incomplete.

For §7 there is a separate, unconditional theorem in Lean. Every countable perfect group embeds in a **two-generator** group with injectivity on homology for every commutative coefficient ring, isometry for the real simplicial seminorm and an isometric linear section on unreduced bounded cohomology in every positive degree, preserving ordinary exactness. It also extends homogeneous quasimorphisms without increasing defect, giving equality of the entire sets of Bavard dual evaluations. This version does not assert recursive presentability.

An integral chain retraction exists in all degrees, even with arbitrary commutative coefficients. For this part the three leaf maps need only be injective. For almost malnormal leaf maps the real simplicial seminorm of every cycle of degree at least three is preserved exactly.

The finite presentation assertion of §4 uses the central extension formulation of superperfectness. The three leaf maps need not even be injective for this part.

For an arbitrary countable group, another embedding in a two-generator group splits bounded cohomology in every positive degree and preserves ordinary exactness in degree three. Its proof uses a shear automorphism of a free product and a correction of the averaged primitive.

**Theorem D is partial.** Given one countable group with one real torus boundary of filling norm greater than three, Lean constructs a two-generator group K with a linear isometric copy of ℓ∞ in exact bounded cohomology in degree three. Every point in that copy stays at its full norm from every class pulled back from a finitely presented group. The example supplying the geometric input in §8 is external. K is obtained by a non-effective diagonal argument, so recursive presentability remains open in this formalization.

**Lemma 13.1 is unconditional.** For arbitrary sequences of integer box bounds, transition rows and rational strips, the project constructs a compact shift with exactly the prescribed invariant-measure averages, integer coboundaries for the transition rows, and a verified Boolean occurrence test for arbitrary finite patterns. The data are supplied by functions, so the procedure computes relative to those functions.

**A stronger shift statement.** For a countable abelian group with enumerable relations and a uniformly given sequence of upper approximations, the integral shift observables recover the prescribed seminorm as the maximum of their integrals. An observable is an integral coboundary exactly on the torsion subgroup. If the names generate modulo torsion, the resulting inclusion of the torsion-free quotient in the integral coinvariants is pure. Lean expresses purity by an exact transfer criterion modulo each integer, even for elements of seminorm zero.

In §21 the project includes a two-generator embedding with a contracting cochain extension, a criterion for the existence of continuum many independent zero-seminorm classes, and a bounded section theorem for restriction in exact bounded cohomology.

**Theorem F is conditional here.** Neither the geometric data of the hyperbolic cover nor the external deflation and hyperbolic extension inputs are constructed in Lean. The [statement map](COVERAGE.md) lists the exact hypotheses for each target. The other parts of Lemma 4.1 and the full realization theorems are outside scope.

## Reading the development

[Challenge.lean](Challenge.lean) contains the definitions and twenty-one statements using Mathlib alone. Each statement has an intentional proof placeholder. [Solution.lean](Solution.lean) imports the separate [proof tree](Proofs) and proves all twenty-one targets. The two §4 bounded cohomology targets are `ZeroSeminorm.diagonal_cocycles` and `ZeroSeminorm.diagonal_isometry`, in degree **n + 2** for n ≥ 1. The §21 targets use the index n for **cohomological degree n + 1**. The principal §21 conclusions are `ZeroSeminorm.free_quotients` and `ZeroSeminorm.embedded_case`.

The proof uses a second wreath product instead of HNN extensions, smooth profiles at two scales instead of a cut-off, and bounded homotopies obtained by coning. See [Proof differences](PROOF-DIFFERENCES.md).

## Reproduction

Run in this directory with Elan and Git available.

    lake exe cache get
    lake build
    lake env lean CheckAxioms.lean

[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json) pin Lean and Mathlib. The axiom audit verifies the imported proof modules, checks every [comparison target](comparator.json) and fails on any dependency outside `propext`, `Classical.choice` and `Quot.sound`. The challenge module must not be imported by the solution.

Run `./compare.sh` separately in the supported Linux environment with Comparator and bubblewrap. A local build and axiom audit do not certify statement comparison or imply registry acceptance.

## Source and credits

The [archived TeX](paper/main.tex) and [checksums](paper/snapshot.json) fix the source used for the statement map. Compile the manuscript with pdfLaTeX in the paper directory until references settle.

Luca Blanchi directed the work. AI systems developed, wrote and reviewed the mathematics and Lean formalization. No human has reviewed the mathematics. Code is distributed under [Apache-2.0](../LICENSE). The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
