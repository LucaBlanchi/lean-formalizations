# Cap products and lower bounds for integral simplicial volume

The main theorem bounds both parity sums of the cap ranks of a relative homology class over any field by its least support size. This project also proves the filtration with additive lengths and local coefficients, the shortening estimates, and the rank bounds for measured coefficients under explicit algebraic hypotheses.

For complex projective n-space the formalization gives a direct proof in singular homology. It constructs the unique nonzero mod-two class in degree 2n and proves its least support size is exactly 2ⁿ. The proof of uniqueness, vanishing above 2n and mod-two Poincaré duality in every degree uses [barycentric subdivision and Mayer–Vietoris](Proofs/Top) for the actual singular chains of the projection model.

For measured coefficients a [finite matrix comparison](Proofs/Trace) computes the dimension after extension of coefficients by the trace of the harmonic projection before extension. This gives bounds for L²-Betti parity sums and the absolute Euler characteristic of one finite model over a whole family of probability actions.

The [statement map](COVERAGE.md) details the hypotheses and limitations, including the duality and dimension comparisons required to interpret the bounds for manifolds.

## Reading the code

[Challenge.lean](Challenge.lean) gives the definitions and statements using only Mathlib. Each statement has an intentional proof placeholder. [Solution.lean](Solution.lean) proves those statements independently of the challenge module. Entry points in the namespace `CapVolume` include

* `parity_bound`, `additive_length`, `local_additive` and `betti_bound` for the simultaneous estimates
* `relative_evaluation` and `relative_cup_rank` for duality over a field on arbitrary pairs
* `combined` and `multiplication_rank` for products in cohomology
* `projective_volume`, `projective_fundamental`, `projective_duality` and `projective_bundle` for §4
* `crossed_rank`, `measured_cap` and `measured_betti` for the crossed-product argument
* `trace_comparison` and `foliated` for the L² comparison and the infima over families.

The proof uses unnormalized simplicial chains and absolute cochains. It works for a simplicial set with a subcomplex, including a space and subspace via Mathlib's singular simplicial set. The cancellation in an even gap is calculated on faces. The p-adic argument selects a translation by induction on a finite sample. See [Proof differences](PROOF-DIFFERENCES.md).

## Reproduction

Run in this directory with Elan and Git available.

    lake exe cache get
    lake build
    lake env lean CheckAxioms.lean

The toolchain and Mathlib revision are pinned by [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). The axiom audit checks the imported proof modules, requires every [comparison target](comparator.json) and fails on any dependency outside `propext`, `Classical.choice` and `Quot.sound`. The challenge module must not be imported by the solution.

Run `./compare.sh` separately in the supported Linux environment with Comparator and bubblewrap. A local build and axiom audit do not certify the statement comparison or imply registry acceptance.

## Source and credits

Luca Blanchi, [Cap Products and Lower Bounds for Integral Simplicial Volume](https://hexagonmath.org/abs/2612.05952v1). The [archived TeX](paper/main.tex) and [checksums](paper/snapshot.json) fix the source used for the statement map. Compile the manuscript with pdfLaTeX in the paper directory until references settle.

Luca Blanchi directed the work. AI systems developed, wrote and reviewed the mathematics and Lean formalization. No human has reviewed the mathematics. Code is distributed under [Apache-2.0](../LICENSE). The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
