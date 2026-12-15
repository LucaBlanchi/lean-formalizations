# Lean formalizations

Each directory is a separate Lake project with its own toolchain, dependency lockfile and proof targets.

| Project | Statements | Proofs | Reproduction |
| --- | --- | --- | --- |
| Irreducibility of random Littlewood polynomials | [Challenge](littlewood/Challenge.lean) | [Solution](littlewood/Solution.lean) | [Instructions](littlewood/README.md) |
| Worst-Case Quantum Query Complexity of Total Boolean Functions at Small Error | [Challenge](quantum-query-bounds/Challenge.lean) | [Solution](quantum-query-bounds/Solution.lean) | [Instructions](quantum-query-bounds/README.md) |
| Counting Integer Matrices with Prescribed Characteristic Polynomial | [Challenge](prescribed-characteristic-polynomial/Challenge.lean) | [Solution](prescribed-characteristic-polynomial/Solution.lean) | [Instructions](prescribed-characteristic-polynomial/README.md) |
| Counting Integer Matrices with Reducible Characteristic Polynomial | [Challenge](reducible-integer-matrices/Challenge.lean) | [Solution](reducible-integer-matrices/Solution.lean) | [Instructions](reducible-integer-matrices/README.md) |

The statement files contain intentional proof holes for comparison. The proof files are built separately. The contributor directed the research. AI systems developed and reviewed the mathematics and the formalization. No human has reviewed the mathematics.

Original code is distributed under [Apache-2.0](LICENSE). Third-party code retains its own licence and attribution.

## Starting a project

Use Python 3.10+ and a checkout of the [official template](https://github.com/PalomarRegistry/PalomarTemplate).
From this repository root, substitute the actual site slug, namespace, declaration names and template location.

    python3 scripts/new_project.py paper-slug PaperNamespace main_bound corollary --template /path/to/PalomarTemplate
    python3 scripts/check_sources.py

The generator creates a draft with the pinned Prescribed environment, independent
Challenge and Solution modules, a proof root, target axiom report, comparator
configuration, metadata template and statement map. It refuses to overwrite an
existing directory. Supply the actual statements, proofs, credits and documentation.
The source check deliberately rejects unfinished drafts. It checks common structural
errors and repository-wide source limits. It does not validate the metadata schema,
the proof, the statement correspondence or the current Palomar policy.

Within the completed project run lake build, lake env lean CheckAxioms.lean and
./compare.sh (Linux with bubblewrap and Comparator). See AGENTS.md for review steps.
