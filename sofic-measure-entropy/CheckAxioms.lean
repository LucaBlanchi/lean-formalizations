module

import Solution
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Audit all declarations in the proof modules, including generated names. -/
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[`SoficEntropy.matching_marginals,
    `SoficEntropy.completion_count,
    `SoficEntropy.class_repair,
    `SoficEntropy.separated_colours,
    `SoficEntropy.coupling_recovery,
    `SoficEntropy.prefix_entropy,
    `SoficEntropy.Permutations.random_expansion,
    `SoficEntropy.Permutations.fix_permutations,
    `SoficEntropy.Permutations.limit_gap,
    `SoficEntropy.Permutations.Names.counting_names,
    `SoficEntropy.Permutations.Names.full_rate,
    `SoficEntropy.Permutations.Names.weak_tests]
  let mut checked : Nat := 0
  let mut found : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if (`Proofs).isPrefixOf mod || mod == `Solution then
      let axs ← collectAxioms name
      for ax in axs do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {name}"
      if targets.contains name then
        logInfo m!"{name}: {axs}"
        found := found + 1
      checked := checked + 1
  unless found == targets.size do throwError "Missing comparison target"
  logInfo m!"Axiom audit passed for {checked} declarations, including all {found} comparison targets."
