module

import Solution
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Audit all declarations in the proof modules, including generated names. -/
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[
    `SpectralMultiplicity.universal_orbits,
    `SpectralMultiplicity.fibre_rank,
    `SpectralMultiplicity.rank_realization,
    `SpectralMultiplicity.simultaneous_averaging,
    `SpectralMultiplicity.separated_times,
    `SpectralMultiplicity.uniform_estimate,
    `SpectralMultiplicity.signed_frequency,
    `SpectralMultiplicity.residual_separation,
    `SpectralMultiplicity.factor_powers,
    `SpectralMultiplicity.rajchman_pieces,
    `SpectralMultiplicity.mixing_systems]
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
