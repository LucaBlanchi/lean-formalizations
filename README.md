# Lean formalizations

Each directory is a separate Lake project with its own toolchain, dependency lockfile and proof targets.

| Project | Statements | Proofs | Reproduction |
| --- | --- | --- | --- |
| [Irreducibility of random Littlewood polynomials](littlewood/paper/main.tex) | [Challenge](littlewood/Challenge.lean) | [Solution](littlewood/Solution.lean) | [Instructions](littlewood/README.md) |
| [Worst-Case Quantum Query Complexity of Total Boolean Functions at Small Error](quantum-query-bounds/paper/main.tex) | [Challenge](quantum-query-bounds/Challenge.lean) | [Solution](quantum-query-bounds/Solution.lean) | [Instructions](quantum-query-bounds/README.md) |
| [Counting Integer Matrices with Prescribed Characteristic Polynomial](prescribed-characteristic-polynomial/paper/main.tex) | [Challenge](prescribed-characteristic-polynomial/Challenge.lean) | [Solution](prescribed-characteristic-polynomial/Solution.lean) | [Instructions](prescribed-characteristic-polynomial/README.md) |
| [Counting Integer Matrices with Reducible Characteristic Polynomial](reducible-integer-matrices/paper/main.tex) | [Challenge](reducible-integer-matrices/Challenge.lean) | [Solution](reducible-integer-matrices/Solution.lean) | [Instructions](reducible-integer-matrices/README.md) |

The statement files contain intentional proof holes for comparison. The proof files are built separately. The contributor directed the research. AI systems developed and reviewed the mathematics and the formalization. No human has reviewed the mathematics.

Each project title links to the standalone LaTeX source. Run pdflatex on main.tex
inside the paper directory until references settle. The source and checksums
travel with the proofs. Links to earlier site archives document provenance only. Use the project directories here for reproduction. Earlier Palomar submissions retain their original
commit and manuscript references.

The Littlewood, Quantum and two matrix manuscripts are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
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
