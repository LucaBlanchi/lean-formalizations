module

import Solution
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Audit all declarations in the proof modules, including generated names. -/
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[`DiagonalAmalgam.glue, `DiagonalAmalgam.glue_injective, `DiagonalAmalgam.cost_preserved, `DiagonalAmalgam.diagonal, `DiagonalAmalgam.first_stage, `DiagonalAmalgam.second_stage, `DiagonalAmalgam.Lattice.any_dense, `DiagonalAmalgam.Lattice.prescribed_values, `DiagonalAmalgam.Two.two_generators, `DiagonalAmalgam.Rot.finite_encoding, `DiagonalAmalgam.Rot.translation_scl, `DiagonalAmalgam.Rot.prescribe, `DiagonalAmalgam.bavard, `DiagonalAmalgam.scl_preserved, `DiagonalAmalgam.promote, `DiagonalAmalgam.promote_cover]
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
