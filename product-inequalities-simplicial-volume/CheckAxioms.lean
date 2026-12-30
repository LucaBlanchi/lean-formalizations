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
    `ProductVolume.euclidean_bound,
    `ProductVolume.simplex_bound,
    `ProductVolume.tournament_bound,
    `ProductVolume.tournament_attainment,
    `ProductVolume.square_bound,
    `ProductVolume.square_local,
    `ProductVolume.square_example,
    `ProductVolume.many_cups,
    `ProductVolume.many_products,
    `ProductVolume.cup_bound,
    `ProductVolume.cross_pairing,
    `ProductVolume.one_vanishes,
    `ProductVolume.shuffle_closed,
    `ProductVolume.lower_cycles,
    `ProductVolume.lower_homology,
    `ProductVolume.gluing,
    `ProductVolume.upper_homology,
    `ProductVolume.Singular.Paired.cycle_of_pairing,
    `ProductVolume.Singular.Paired.exact_decomposition,
    `ProductVolume.Singular.Paired.test_criterion,
    `ProductVolume.Singular.Paired.surface_reduction]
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
