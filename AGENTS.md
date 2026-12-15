# Lean projects for Palomar

Start in this repository, one Lake project per paper. Preserve verified commits and historical source links. The current policy takes precedence over this checklist.

1. Read the live submission policy, specification and formalization.yaml instructions linked from https://submit.palomar-registry.org/llms.txt. Follow README to scaffold a project. Check the pinned toolchain and Mathlib revision before development.
2. Agree the exact mathematical scope first. Write small independent Challenge declarations with explicit hypotheses, quantifiers, types and documentation. Use Mathlib imports only. Match fully qualified names in Solution and comparator.json. Proof placeholders are confined to Challenge targets. Never import Challenge in the proof tree. Expose relevant definitions and imports.
3. Start every Lean file with module. Keep each below 10,000 physical lines and Challenge below 1,000 lines and 100 KiB. No Lean symlinks. Split implementation modules early. Check the entire repository, including vendored code.
4. Maintain formalization.yaml, README, provenance, licences, statement map and differences as work proceeds. Record actual tools, review and limitations. Cite the exact paper commit and path. Never infer author endorsement, registry status or permissions.
5. Run scripts/check_sources.py. Run a clean Lake build, audit all project declarations and inspect target axioms, then run Comparator on Linux against the same revision. Check the official metadata schema and the entire submission profile. Independently compare Challenge to the paper. Local checks and compilation alone do not constitute registry acceptance.
6. Generate any site archive from the verified project snapshot with checksums and instructions. Do not fork another editable Lean copy. Submit only on explicit authorization for the repository, commit, configuration and role. Registration is separate.
