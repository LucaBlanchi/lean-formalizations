module

import Solution
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Check the entire imported proof development by originating module, including
generated declarations outside the main namespace. The statement module with
its deliberately missing proofs must stay absent from this dependency tree. -/
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[
    `BoundaryMinors.unit_bound,
    `BoundaryMinors.minor_bound,
    `BoundaryMinors.lift_mod_prime,
    `BoundaryMinors.alternating_structure,
    `BoundaryMinors.singular_thresholds,
    `BoundaryMinors.singular_gap,
    `BoundaryMinors.cap_length,
    `BoundaryMinors.spectral_mass,
    `BoundaryMinors.spectral_lower,
    `BoundaryMinors.determinant_lower,
    `BoundaryMinors.torsion_profile,
    `BoundaryMinors.coefficient_exponents,
    `BoundaryMinors.denominator_bounds,
    `BoundaryMinors.volume_interval,
    `BoundaryMinors.deep_torsion,
    `BoundaryMinors.residual_betti,
    `BoundaryMinors.residual_volume,
    `BoundaryMinors.torsion_order,
    `BoundaryMinors.torsion_support,
    `BoundaryMinors.class_thresholds,
    `BoundaryMinors.class_gap,
    `BoundaryMinors.top_generators,
    `BoundaryMinors.nonzero_degree,
    `BoundaryMinors.large_prime_agreement,
    `BoundaryMinors.eventual_agreement,
    `BoundaryMinors.parity_floor,
    `BoundaryMinors.two_term_volume,
    `BoundaryMinors.prescribed_volumes,
    `BoundaryMinors.stable_vanishing,
    `BoundaryMinors.stable_lower,
    `BoundaryMinors.product_growth,
    `BoundaryMinors.stable_product,
    `BoundaryMinors.assembled_products,
    `BoundaryMinors.stable_sources,
    `BoundaryMinors.cover_transfer]
  let modules := env.header.moduleNames
  if modules.contains `Challenge then throwError "Challenge imported in proof tree"
  let mut checked : Nat := 0
  let mut found : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let src := modules[idx.toNat]!
    unless src == `Solution || (`Proofs).isPrefixOf src do continue
    let axs ← collectAxioms name
    for ax in axs do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
    if targets.contains name then
      logInfo m!"{name}: {axs}"
      found := found + 1
    checked := checked + 1
  unless found == targets.size do throwError "Missing comparison target"
  logInfo m!"Axiom audit passed for {checked} declarations, including all {found} comparison targets."
