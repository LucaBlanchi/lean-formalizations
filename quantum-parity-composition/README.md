# Dual Polynomial Extraction and Exact Composition in Quantum Query Complexity

Lean 4 and Mathlib proofs of the eleven numbered results, with forty comparison targets. The development includes complex bit queries, the Fano plane example, substitution into every input block, the Fourier unit ball at all levels, the uniform asymptotic in Corollary 9 and all three models in Lemma 10. The statement map records the boundary for auxiliary calculations, including the specialization of the norm maximum to one missing character.

- [Statement map and proof differences](COVERAGE.md)
- [Manuscript](paper/main.tex) and [snapshot provenance](paper/snapshot.json)
- [Hexagon preprint](https://hexagonmath.org/abs/2612.03026v1)
- [Challenge](Challenge.lean) and [solution](Solution.lean)

## Reproduction

From this directory, with elan installed, run

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

The pinned toolchain and Mathlib revision appear in lean-toolchain and lakefile.toml. The comparison targets have intentional proof placeholders only in Challenge.lean. Solution.lean and its dependencies are independent of Challenge.lean.

## Provenance

Luca Blanchi directed the project. OpenAI Codex (GPT-6) developed and checked these proofs with Lean 4 and Mathlib. There has been no human mathematical review. Local compilation does not establish Palomar registration. The code is under the repository’s Apache-2.0 licence.

The Gram and change-of-basis modules and the realification helpers adapt parts of the sibling [Direct Product and XOR](../quantum-direct-product-xor-exponents/README.md) development under the same licence. The proof of Corollary 9 uses the even-parity compression idea from the [small-error manuscript](../quantum-query-bounds/paper/main.tex). It includes a separate proof of the required row selection and tail estimates. All Lean dependencies beyond this project are in the pinned Mathlib environment.
