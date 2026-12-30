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
    `CapVolume.cap_descends,
    `CapVolume.ring_filtration,
    `CapVolume.parity_bound,
    `CapVolume.singular_betti,
    `CapVolume.integral_euler,
    `CapVolume.ring_length,
    `CapVolume.averaging,
    `CapVolume.finite_shortening,
    `CapVolume.exponential,
    `CapVolume.torsion_shortening,
    `CapVolume.combined,
    `CapVolume.padic_integers,
    `CapVolume.padic_field,
    `CapVolume.cup_to_caps,
    `CapVolume.prime_bound,
    `CapVolume.extremal,
    `CapVolume.even_rounding,
    `CapVolume.additive_length,
    `CapVolume.local_descends,
    `CapVolume.local_additive,
    `CapVolume.local_length,
    `CapVolume.local_field,
    `CapVolume.local_betti,
    `CapVolume.projective_volume,
    `CapVolume.crossed_descends,
    `CapVolume.crossed_rank,
    `CapVolume.measured_cap,
    `CapVolume.measured_betti,
    `CapVolume.projective_bundle,
    `CapVolume.multiplication_rank,
    `CapVolume.evaluation_duality,
    `CapVolume.betti_bound,
    `CapVolume.pairing_rank,
    `CapVolume.projective_fundamental,
    `CapVolume.projective_duality,
    `CapVolume.trace_comparison,
    `CapVolume.foliated,
    `CapVolume.relative_evaluation,
    `CapVolume.relative_cup_rank]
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
