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
    `ZeroSeminorm.bounded_section,
    `ZeroSeminorm.diagonal_embedding,
    `ZeroSeminorm.countable_retract,
    `ZeroSeminorm.free_reduction,
    `ZeroSeminorm.cover_classes,
    `ZeroSeminorm.orbit_dimension,
    `ZeroSeminorm.section_fps,
    `ZeroSeminorm.free_quotients,
    `ZeroSeminorm.embedded_case,
    `ZeroSeminorm.diagonal_cocycles,
    `ZeroSeminorm.diagonal_isometry,
    `ZeroSeminorm.perfect_compression,
    `ZeroSeminorm.diagonal_presentation,
    `ZeroSeminorm.diagonal_homology,
    `ZeroSeminorm.diagonal_real_cost,
    `ZeroSeminorm.arbitrary_compression,
    `ZeroSeminorm.degree_three,
    `ZeroSeminorm.shift_encoding,
    `ZeroSeminorm.shift_occurrence,
    `ZeroSeminorm.computable_cost,
    `ZeroSeminorm.shift_faithful]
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
