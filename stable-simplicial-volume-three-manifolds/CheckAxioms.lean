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
    `JSJLocal.Transport.lifted_count,
    `JSJLocal.tree_bound,
    `JSJLocal.large_simplices,
    `JSJLocal.vanishing,
    `JSJLocal.sphere_cover,
    `JSJLocal.positive_volume,
    `JSJLocal.cofinal_limit,
    `JSJLocal.horoball_basis,
    `JSJLocal.ideal_points,
    `JSJLocal.convex_homotopy,
    `JSJLocal.cusp_homotopy,
    `JSJLocal.straightening,
    `JSJLocal.natural_faces,
    `JSJLocal.linear_transport,
    `JSJLocal.relative_prism,
    `JSJLocal.fixed_tower,
    `JSJLocal.cofinal_tower,
    `JSJLocal.tower_separation,
    `JSJLocal.support_estimate]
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
