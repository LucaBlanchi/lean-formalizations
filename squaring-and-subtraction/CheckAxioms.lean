module

import Solution
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Audit all declarations in the proof modules, including generated names. -/
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[`AMC.stable_minima, `AMC.deletion, `AMC.closure_identity, `AMC.stable_extension, `AMC.initial_segments, `AMC.global_type, `AMC.stable_length, `AMC.quartic_separation, `AMC.seven_ones, `AMC.persistent_gains, `AMC.subtraction_gap, `AMC.polynomial_dichotomy, `AMC.first_bounded_offset, `AMC.unbounded_horizon, `AMC.finite_horizon, `AMC.stabilizing_index, `AMC.stable_separation, `AMC.below_leading, `AMC.strict_gain, `AMC.uniform_upper, `AMC.bounded_simulation, `AMC.selected_outputs, `AMC.polynomial_upper, `AMC.single_subtraction, `AMC.one_step_rate, `AMC.typical_monic_rate, `AMC.typical_subtraction_rate, `AMC.effective_simulation, `AMC.bounded_horizon, `AMC.stable_dichotomy]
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
