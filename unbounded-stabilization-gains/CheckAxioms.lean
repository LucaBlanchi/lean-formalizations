module

import Solution
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Audit all declarations in the proof modules, including generated names. -/
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[`ChainLengths.increasing_minimum, `ChainLengths.stable_minimum, `ChainLengths.shell_counts, `ChainLengths.logarithmic_asymptotics, `ChainLengths.typical, `ChainLengths.exact_distribution, `ChainLengths.product_schedules, `ChainLengths.prescribed_gain, `ChainLengths.maximum_gain, `ChainLengths.persistent_gain, `ChainLengths.odd_shell_upper]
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
