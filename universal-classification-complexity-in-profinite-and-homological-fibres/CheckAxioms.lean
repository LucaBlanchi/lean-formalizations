module

import Solution
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Audit all declarations in the proof modules, including generated names. -/
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[
    `ProfiniteFibres.invisible_overgroup,
    `ProfiniteFibres.rigid_action,
    `ProfiniteFibres.encode_words,
    `ProfiniteFibres.all_word_problems,
    `ProfiniteFibres.theorem_A,
    `ProfiniteFibres.theorem_B_groups,
    `ProfiniteFibres.affine_embedding,
    `ProfiniteFibres.dilated_retracts,
    `ProfiniteFibres.abelian_inflation,
    `ProfiniteFibres.bounded_diagrams,
    `ProfiniteFibres.compared_families,
    `ProfiniteFibres.chain_diagrams,
    `ProfiniteFibres.farber_towers,
    `ProfiniteFibres.split_comparisons,
    `ProfiniteFibres.positive_surface_covers,
    `ProfiniteFibres.abelian_seminorm,
    `ProfiniteFibres.scalar_homology,
    `ProfiniteFibres.projected_families,
    `ProfiniteFibres.integral_diagrams,
    `ProfiniteFibres.local_diagrams,
    `ProfiniteFibres.one_ended_covers,
    `ProfiniteFibres.homology_obstruction,
    `ProfiniteFibres.local_products]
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
