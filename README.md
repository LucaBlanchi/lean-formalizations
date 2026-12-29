# Lean formalizations

Each directory is a separate Lake project with its own toolchain, dependency lockfile and proof targets.

| Project | Statements | Proofs | Reproduction |
| --- | --- | --- | --- |
| [Irreducibility of random Littlewood polynomials](littlewood/paper/main.tex) | [Challenge](littlewood/Challenge.lean) | [Solution](littlewood/Solution.lean) | [Instructions](littlewood/README.md) |
| [Worst-Case Quantum Query Complexity of Total Boolean Functions at Small Error](quantum-query-bounds/paper/main.tex) | [Challenge](quantum-query-bounds/Challenge.lean) | [Solution](quantum-query-bounds/Solution.lean) | [Instructions](quantum-query-bounds/README.md) |
| [Counting Integer Matrices with Prescribed Characteristic Polynomial](prescribed-characteristic-polynomial/paper/main.tex) | [Challenge](prescribed-characteristic-polynomial/Challenge.lean) | [Solution](prescribed-characteristic-polynomial/Solution.lean) | [Instructions](prescribed-characteristic-polynomial/README.md) |
| [Counting Integer Matrices with Reducible Characteristic Polynomial](reducible-integer-matrices/paper/main.tex) | [Challenge](reducible-integer-matrices/Challenge.lean) | [Solution](reducible-integer-matrices/Solution.lean) | [Instructions](reducible-integer-matrices/README.md) |

## Further formalizations

Coverage varies from individual lemmas to all main theorems. Read the scope for hypotheses, omissions and changes of proof. The counts link to named comparison targets, not a count of manuscript theorems. Inclusion here does not imply registration with Palomar.

| Manuscript | Targets | Coverage | Lean | Reproduction | Hexagon |
| --- | ---: | --- | --- | --- | --- |
| [A Short Proof of Mnëv's Universal Partition Theorem](mnev-universal-partition-theorem/paper/main.tex) | [2](mnev-universal-partition-theorem/Challenge.lean) | [Scope](mnev-universal-partition-theorem/README.md) | [Proofs](mnev-universal-partition-theorem/Solution.lean) | [Guide](mnev-universal-partition-theorem/README.md) | [2612.07349v2](https://hexagonmath.org/abs/2612.07349v2) |
| [A Short Proof of the Green–Tao Theorem](green-tao-relative-removal/paper/main.tex) | [10](green-tao-relative-removal/Challenge.lean) | [Scope](green-tao-relative-removal/COVERAGE.md) | [Proofs](green-tao-relative-removal/Solution.lean) | [Guide](green-tao-relative-removal/README.md) | [2612.07368v2](https://hexagonmath.org/abs/2612.07368v2) |
| [A Short Solution of Hilbert's Fifth Problem](hilbert-fifth-problem/paper/main.tex) | [10](hilbert-fifth-problem/Challenge.lean) | [Scope](hilbert-fifth-problem/COVERAGE.md) | [Proofs](hilbert-fifth-problem/Solution.lean) | [Guide](hilbert-fifth-problem/README.md) | [2612.07413v2](https://hexagonmath.org/abs/2612.07413v2) |
| [Addition–Multiplication Chains for Integers and Their Squares](squaring-and-subtraction/paper/main.tex) | [24](squaring-and-subtraction/Challenge.lean) | [Scope](squaring-and-subtraction/COVERAGE.md) | [Proofs](squaring-and-subtraction/Solution.lean) | [Guide](squaring-and-subtraction/README.md) | [2612.08738v2](https://hexagonmath.org/abs/2612.08738v2) |
| [Addition–Multiplication Chains for Polynomial Values and Powers](comparing-polynomial-values/paper/main.tex) | [13](comparing-polynomial-values/Challenge.lean) | [Scope](comparing-polynomial-values/README.md) | [Proofs](comparing-polynomial-values/Solution.lean) | [Guide](comparing-polynomial-values/README.md) | [2612.10533v1](https://hexagonmath.org/abs/2612.10533v1) |
| [An Elementary Proof That Every Nonnegative Real Number Is an L²-Betti Number](lamplighter-kernel-dimensions/paper/main.tex) | [3](lamplighter-kernel-dimensions/Challenge.lean) | [Scope](lamplighter-kernel-dimensions/README.md) | [Proofs](lamplighter-kernel-dimensions/Solution.lean) | [Guide](lamplighter-kernel-dimensions/README.md) | [2612.07312v2](https://hexagonmath.org/abs/2612.07312v2) |
| [Arbitrarily Large Strong Sibling Families of Finite p-Groups](strong-siblings-finite-p-groups/paper/main.tex) | [2](strong-siblings-finite-p-groups/Challenge.lean) | [Scope](strong-siblings-finite-p-groups/COVERAGE.md) | [Proofs](strong-siblings-finite-p-groups/Solution.lean) | [Guide](strong-siblings-finite-p-groups/README.md) | [2612.03210v1](https://hexagonmath.org/abs/2612.03210v1) |
| [Cap Products and Lower Bounds for Integral Simplicial Volume](cap-products-simplicial-volume/paper/main.tex) | [33](cap-products-simplicial-volume/Challenge.lean) | [Scope](cap-products-simplicial-volume/COVERAGE.md) | [Proofs](cap-products-simplicial-volume/Solution.lean) | [Guide](cap-products-simplicial-volume/README.md) | [2612.05952v1](https://hexagonmath.org/abs/2612.05952v1) |
| [Coloring Equivalence and Duality for Finite Alexander Quandles](alexander-quandle-colorings/paper/main.tex) | [2](alexander-quandle-colorings/Challenge.lean) | [Scope](alexander-quandle-colorings/COVERAGE.md) | [Proofs](alexander-quandle-colorings/Solution.lean) | [Guide](alexander-quandle-colorings/README.md) | [2612.02829v3](https://hexagonmath.org/abs/2612.02829v3) |
| [Dense Spectra of Simplicial Volume with Fixed Fundamental Group](simplicial-volume-fixed-fundamental-group/paper/main.tex) | [6](simplicial-volume-fixed-fundamental-group/Challenge.lean) | [Scope](simplicial-volume-fixed-fundamental-group/COVERAGE.md) | [Proofs](simplicial-volume-fixed-fundamental-group/Solution.lean) | [Guide](simplicial-volume-fixed-fundamental-group/README.md) | [2612.03371v1](https://hexagonmath.org/abs/2612.03371v1) |
| [Direct Product and XOR Exponents in Quantum Query Complexity](quantum-direct-product-xor-exponents/paper/main.tex) | [14](quantum-direct-product-xor-exponents/Challenge.lean) | [Scope](quantum-direct-product-xor-exponents/COVERAGE.md) | [Proofs](quantum-direct-product-xor-exponents/Solution.lean) | [Guide](quantum-direct-product-xor-exponents/README.md) | [2612.05950v2](https://hexagonmath.org/abs/2612.05950v2) |
| [Dual Polynomial Extraction and Exact Composition in Quantum Query Complexity](quantum-parity-composition/paper/main.tex) | [20](quantum-parity-composition/Challenge.lean) | [Scope](quantum-parity-composition/COVERAGE.md) | [Proofs](quantum-parity-composition/Solution.lean) | [Guide](quantum-parity-composition/README.md) | [2612.03026v1](https://hexagonmath.org/abs/2612.03026v1) |
| [Ehrhart Periods and McMullen Indices of Rational Polytopes](ehrhart-periods-mcmullen-indices/paper/main.tex) | [7](ehrhart-periods-mcmullen-indices/Challenge.lean) | [Scope](ehrhart-periods-mcmullen-indices/COVERAGE.md) | [Proofs](ehrhart-periods-mcmullen-indices/Solution.lean) | [Guide](ehrhart-periods-mcmullen-indices/README.md) | [2612.03939v2](https://hexagonmath.org/abs/2612.03939v2) |
| [Finite Homomorphism Tests for Group Extensions and Subgroup Profiles of p-Groups](finite-homomorphism-tests-subgroup-profiles/paper/main.tex) | [3](finite-homomorphism-tests-subgroup-profiles/Challenge.lean) | [Scope](finite-homomorphism-tests-subgroup-profiles/COVERAGE.md) | [Proofs](finite-homomorphism-tests-subgroup-profiles/Solution.lean) | [Guide](finite-homomorphism-tests-subgroup-profiles/README.md) | [2612.03179v2](https://hexagonmath.org/abs/2612.03179v2) |
| [Homotopy Finiteness and Integral Simplicial Volume](cohomology-rings-bounded-fundamental-cycles/paper/main.tex) | [6](cohomology-rings-bounded-fundamental-cycles/Challenge.lean) | [Scope](cohomology-rings-bounded-fundamental-cycles/COVERAGE.md) | [Proofs](cohomology-rings-bounded-fundamental-cycles/Solution.lean) | [Guide](cohomology-rings-bounded-fundamental-cycles/README.md) | [2612.05966v3](https://hexagonmath.org/abs/2612.05966v3) |
| [Integral and p-Adic Simplicial Volumes of Real Projective Spaces and Lens Spaces](simplicial-volumes-projective-lens-spaces/paper/main.tex) | [8](simplicial-volumes-projective-lens-spaces/Challenge.lean) | [Scope](simplicial-volumes-projective-lens-spaces/COVERAGE.md) | [Proofs](simplicial-volumes-projective-lens-spaces/Solution.lean) | [Guide](simplicial-volumes-projective-lens-spaces/README.md) | [2612.03086v1](https://hexagonmath.org/abs/2612.03086v1) |
| [Logarithmic Lower Bounds for Permutation Stability of Solvable Baumslag–Solitar Groups](baumslag-solitar-stability/paper/main.tex) | [5](baumslag-solitar-stability/Challenge.lean) | [Scope](baumslag-solitar-stability/COVERAGE.md) | [Proofs](baumslag-solitar-stability/Solution.lean) | [Guide](baumslag-solitar-stability/README.md) | [2612.03020v1](https://hexagonmath.org/abs/2612.03020v1) |
| [Non-Archimedean Simplicial Volume of Three-Manifolds and Approximation in Towers](stable-simplicial-volume-three-manifolds/paper/main.tex) | [18](stable-simplicial-volume-three-manifolds/Challenge.lean) | [Scope](stable-simplicial-volume-three-manifolds/COVERAGE.md) | [Proofs](stable-simplicial-volume-three-manifolds/Solution.lean) | [Guide](stable-simplicial-volume-three-manifolds/README.md) | [2612.05953v1](https://hexagonmath.org/abs/2612.05953v1) |
| [Optimality and Rigidity of the MANOVA Law for Random Subframes](manova-random-subframes/paper/main.tex) | [23](manova-random-subframes/Challenge.lean) | [Scope](manova-random-subframes/COVERAGE.md) | [Proofs](manova-random-subframes/Solution.lean) | [Guide](manova-random-subframes/README.md) | [2612.09655v1](https://hexagonmath.org/abs/2612.09655v1) |
| [p-Adic Approximation of Betti Numbers and Torsion in Non-Normal Towers](non-normal-towers-p-adic-approximation/paper/main.tex) | [34](non-normal-towers-p-adic-approximation/Challenge.lean) | [Scope](non-normal-towers-p-adic-approximation/README.md) | [Proofs](non-normal-towers-p-adic-approximation/Solution.lean) | [Guide](non-normal-towers-p-adic-approximation/README.md) | [2612.03378v1](https://hexagonmath.org/abs/2612.03378v1) |
| [Product Inequalities for Simplicial Volume](product-inequalities-simplicial-volume/paper/main.tex) | [17](product-inequalities-simplicial-volume/Challenge.lean) | [Scope](product-inequalities-simplicial-volume/COVERAGE.md) | [Proofs](product-inequalities-simplicial-volume/Solution.lean) | [Guide](product-inequalities-simplicial-volume/README.md) | [2612.05965v3](https://hexagonmath.org/abs/2612.05965v3) |
| [Realization and Integrality of p-Adic Betti Numbers](p-adic-betti-numbers/paper/main.tex) | [7](p-adic-betti-numbers/Challenge.lean) | [Scope](p-adic-betti-numbers/README.md) | [Proofs](p-adic-betti-numbers/Solution.lean) | [Guide](p-adic-betti-numbers/README.md) | [2612.03370v3](https://hexagonmath.org/abs/2612.03370v3) |
| [Realization of L²-Torsion Polytopes in Low Dimensions](l2-torsion-polytopes/paper/main.tex) | [4](l2-torsion-polytopes/Challenge.lean) | [Scope](l2-torsion-polytopes/README.md) | [Proofs](l2-torsion-polytopes/Solution.lean) | [Guide](l2-torsion-polytopes/README.md) | [2612.03372v1](https://hexagonmath.org/abs/2612.03372v1) |
| [Self-Similarity and Order Types of Addition Chain Defects](derived-sets-addition-chain-defects/paper/main.tex) | [7](derived-sets-addition-chain-defects/Challenge.lean) | [Scope](derived-sets-addition-chain-defects/COVERAGE.md) | [Proofs](derived-sets-addition-chain-defects/Solution.lean) | [Guide](derived-sets-addition-chain-defects/README.md) | [2612.03038v1](https://hexagonmath.org/abs/2612.03038v1) |
| [Sharp Degree Bounds for Eliminating the Radical Rule in Polynomial Calculus](radical-rule-polynomial-calculus/paper/main.tex) | [10](radical-rule-polynomial-calculus/Challenge.lean) | [Scope](radical-rule-polynomial-calculus/COVERAGE.md) | [Proofs](radical-rule-polynomial-calculus/Solution.lean) | [Guide](radical-rule-polynomial-calculus/README.md) | [2612.03018v1](https://hexagonmath.org/abs/2612.03018v1) |
| [Sharp Separations in Weakly Unbounded-Error Query Complexity](weakly-unbounded-quantum-queries/paper/main.tex) | [13](weakly-unbounded-quantum-queries/Challenge.lean) | [Scope](weakly-unbounded-quantum-queries/COVERAGE.md) | [Proofs](weakly-unbounded-quantum-queries/Solution.lean) | [Guide](weakly-unbounded-quantum-queries/README.md) | [2612.03050v1](https://hexagonmath.org/abs/2612.03050v1) |
| [Spectral Multiplicity Sets of Mixing Transformations](spectral-multiplicities-ergodic-transformations/paper/main.tex) | [9](spectral-multiplicities-ergodic-transformations/Challenge.lean) | [Scope](spectral-multiplicities-ergodic-transformations/README.md) | [Proofs](spectral-multiplicities-ergodic-transformations/Solution.lean) | [Guide](spectral-multiplicities-ergodic-transformations/README.md) | [2612.03847v4](https://hexagonmath.org/abs/2612.03847v4) |
| [Spectral Radii of Cayley Graphs of Fixed Degree](spectral-radii-cayley-graphs-fixed-degree/paper/main.tex) | [8](spectral-radii-cayley-graphs-fixed-degree/Challenge.lean) | [Scope](spectral-radii-cayley-graphs-fixed-degree/COVERAGE.md) | [Proofs](spectral-radii-cayley-graphs-fixed-degree/Solution.lean) | [Guide](spectral-radii-cayley-graphs-fixed-degree/README.md) | [2612.10263v1](https://hexagonmath.org/abs/2612.10263v1) |
| [Stabilization and the Distribution of Addition Chain Lengths](unbounded-stabilization-gains/paper/main.tex) | [7](unbounded-stabilization-gains/Challenge.lean) | [Scope](unbounded-stabilization-gains/COVERAGE.md) | [Proofs](unbounded-stabilization-gains/Solution.lean) | [Guide](unbounded-stabilization-gains/README.md) | [2612.08720v1](https://hexagonmath.org/abs/2612.08720v1) |
| [The Finite Residual and the Borel Complexity of Group Classification](finite-residual-spectral-fibres-cayley-graphs/paper/main.tex) | [1](finite-residual-spectral-fibres-cayley-graphs/Challenge.lean) | [Scope](finite-residual-spectral-fibres-cayley-graphs/COVERAGE.md) | [Proofs](finite-residual-spectral-fibres-cayley-graphs/Solution.lean) | [Guide](finite-residual-spectral-fibres-cayley-graphs/README.md) | [2612.10331v1](https://hexagonmath.org/abs/2612.10331v1) |
| [The Joint Range of Cheeger Constants and Random Walk Speeds on Cayley Graphs](cheeger-constants-random-walk-speeds/paper/main.tex) | [6](cheeger-constants-random-walk-speeds/Challenge.lean) | [Scope](cheeger-constants-random-walk-speeds/COVERAGE.md) | [Proofs](cheeger-constants-random-walk-speeds/Solution.lean) | [Guide](cheeger-constants-random-walk-speeds/README.md) | [2612.03720v1](https://hexagonmath.org/abs/2612.03720v1) |
| [The Range of Sofic Measure Entropy](sofic-measure-entropy/paper/main.tex) | [6](sofic-measure-entropy/Challenge.lean) | [Scope](sofic-measure-entropy/README.md) | [Proofs](sofic-measure-entropy/Solution.lean) | [Guide](sofic-measure-entropy/README.md) | [2612.03763v1](https://hexagonmath.org/abs/2612.03763v1) |
| [Torsion, Exceptional Primes and Stable Integral Simplicial Volume](torsion-arithmetic-simplicial-volume/paper/main.tex) | [6](torsion-arithmetic-simplicial-volume/Challenge.lean) | [Scope](torsion-arithmetic-simplicial-volume/COVERAGE.md) | [Proofs](torsion-arithmetic-simplicial-volume/Solution.lean) | [Guide](torsion-arithmetic-simplicial-volume/README.md) | [2612.05964v3](https://hexagonmath.org/abs/2612.05964v3) |
| [Universal Classification Complexity in Profinite and Homological Fibres](universal-classification-complexity-in-profinite-and-homological-fibres/paper/main.tex) | [3](universal-classification-complexity-in-profinite-and-homological-fibres/Challenge.lean) | [Scope](universal-classification-complexity-in-profinite-and-homological-fibres/README.md) | [Proofs](universal-classification-complexity-in-profinite-and-homological-fibres/Solution.lean) | [Guide](universal-classification-complexity-in-profinite-and-homological-fibres/README.md) | [2612.09651v1](https://hexagonmath.org/abs/2612.09651v1) |
| [Universal Groups for Stable Commutator Length and Simplicial Volume](stable-commutator-length-simplicial-volume/paper/main.tex) | [11](stable-commutator-length-simplicial-volume/Challenge.lean) | [Scope](stable-commutator-length-simplicial-volume/COVERAGE.md) | [Proofs](stable-commutator-length-simplicial-volume/Solution.lean) | [Guide](stable-commutator-length-simplicial-volume/README.md) | [2612.07318v3](https://hexagonmath.org/abs/2612.07318v3) |
| [Universal Groups, Simplicial Seminorms and Bounded Cohomology](integral-homology-simplicial-seminorms/paper/main.tex) | [21](integral-homology-simplicial-seminorms/Challenge.lean) | [Scope](integral-homology-simplicial-seminorms/COVERAGE.md) | [Proofs](integral-homology-simplicial-seminorms/Solution.lean) | [Guide](integral-homology-simplicial-seminorms/README.md) | [2612.09284v2](https://hexagonmath.org/abs/2612.09284v2) |
| [Word Probabilities and Joint Distributions on Finite Groups](joint-word-distributions/paper/main.tex) | [4](joint-word-distributions/Challenge.lean) | [Scope](joint-word-distributions/COVERAGE.md) | [Proofs](joint-word-distributions/Solution.lean) | [Guide](joint-word-distributions/README.md) | [2612.03211v2](https://hexagonmath.org/abs/2612.03211v2) |

## Reproduction and licensing

The statement files contain intentional proof holes for comparison. The proof files are built separately. The contributor directed the research. AI systems developed and reviewed the mathematics and the formalization. No human has reviewed the mathematics.

Each project title links to the standalone LaTeX source. Run pdflatex on main.tex
inside the paper directory until references settle. The source and checksums
travel with the proofs. Links to earlier site archives document provenance only. Use the project directories here for reproduction. Earlier Palomar submissions retain their original
commit and manuscript references.

The manuscripts are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
Project READMEs link to Hexagon records when public.

Original code is distributed under [Apache-2.0](LICENSE). Third-party code retains its own licence and attribution.

## Starting a project

Use Python 3.10+ and a checkout of the [official template](https://github.com/PalomarRegistry/PalomarTemplate).
From this repository root, substitute the actual site slug, namespace, declaration names and template location.

    python3 scripts/new_project.py paper-slug PaperNamespace main_bound corollary --template /path/to/PalomarTemplate
    python3 scripts/check_sources.py

The generator freezes the committed manuscript from the sibling lucablanchi.it
checkout. Use --site PATH and --revision COMMIT to choose a different checkout
or revision. For an existing project, run:

    python3 scripts/snapshot.py paper-slug --revision COMMIT

The script copies the manuscript and any referenced site verification files,
omitting site-only metadata comments. It records SHA-256 checksums in
paper/snapshot.json. Use --replace only after reviewing a manuscript change.
Commit the snapshot first. In formalization.yaml use the permanent GitHub
URL of that commit's paper/main.tex as the source id and the versioned Hexagon
record as location when available. Link to paper/main.tex from the project
README and statement map. Keep old registrations tied to their submitted commits.

The generator creates a draft with the pinned Prescribed environment, independent
Challenge and Solution modules, a proof root, target axiom report, comparator
configuration, metadata template and statement map. It refuses to overwrite an
existing directory. Supply the actual statements, proofs, credits and documentation.
The source check deliberately rejects unfinished drafts. It checks common structural
errors and repository-wide source limits. It does not validate the metadata schema,
the proof, the statement correspondence or the current Palomar policy.

Within the completed project run lake build, lake env lean CheckAxioms.lean and
./compare.sh (Linux with bubblewrap and Comparator). See AGENTS.md for review steps.
