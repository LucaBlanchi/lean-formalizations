module

import Solution
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Audit all declarations in the proof modules, including generated names. -/
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[`PolyPowers.power_order, `PolyPowers.eventual_power_gaps, `PolyPowers.exponent_semigroup, `PolyPowers.monic_exponent_semigroup, `PolyPowers.joint_power_comparison, `PolyPowers.family_stabilization, `PolyPowers.vector_order, `PolyPowers.eventual_vector_gaps, `PolyPowers.poset_orders, `PolyPowers.joint_intervals, `PolyPowers.monic_comparison, `PolyPowers.polynomial_comparison, `PolyPowers.rational_function_comparison, `PolyPowers.universal_intervals, `PolyPowers.logarithmic_intervals, `PolyPowers.joint_power_rate, `PolyPowers.joint_power_cutoff, `PolyPowers.monic_test_count]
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
