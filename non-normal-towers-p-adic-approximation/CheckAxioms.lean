module

import Solution
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Audit all declarations in the proof modules, including generated names. -/
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[
    `NonNormalTower.bar_comparison,
    `NonNormalTower.power_subgroups,
    `NonNormalTower.residual_p,
    `NonNormalTower.vertical_injective,
    `NonNormalTower.normal_limits,
    `NonNormalTower.varying_targets,
    `NonNormalTower.simultaneous_prescription,
    `NonNormalTower.finite_set_bound,
    `NonNormalTower.rational_approximation,
    `NonNormalTower.prime_approximation,
    `NonNormalTower.torsion_approximation,
    `NonNormalTower.compact_descent,
    `NonNormalTower.sharp_rank,
    `NonNormalTower.sharp_prime,
    `NonNormalTower.sharp_torsion,
    `NonNormalTower.transitive_criterion,
    `NonNormalTower.basis_tests,
    `NonNormalTower.transitive_rational,
    `NonNormalTower.transitive_finite,
    `NonNormalTower.transitive_torsion,
    `NonNormalTower.sharp_bouquet,
    `NonNormalTower.compare_coefficients,
    `NonNormalTower.joint_limits,
    `NonNormalTower.cellular_rational,
    `NonNormalTower.cellular_prime,
    `NonNormalTower.cellular_torsion,
    `NonNormalTower.criterion_rational,
    `NonNormalTower.criterion_finite,
    `NonNormalTower.criterion_torsion,
    `NonNormalTower.virtual_basis,
    `NonNormalTower.normal_criterion,
    `NonNormalTower.cardinality_criterion,
    `NonNormalTower.cyclic_model,
    `NonNormalTower.sharp_coefficients,
    `NonNormalTower.cellular_chain,
    `NonNormalTower.universal_boundary]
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
