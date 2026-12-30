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
    `CyclicBar.even_minimum,
    `CyclicBar.odd_minimum,
    `CyclicBar.lens_minimum,
    `CyclicBar.integral_minimum,
    `CyclicBar.two_adic_minimum,
    `CyclicBar.two_adic_lens_bound,
    `CyclicBar.precision_bound,
    `CyclicBar.three_word_classification,
    `CyclicBar.lens_orientation,
    `CyclicBar.projective_weightless,
    `CyclicBar.projective_volumes,
    `CyclicBar.lens_weightless,
    `CyclicBar.lens_integral_adic,
    `CyclicBar.lens_rational_adic,
    `CyclicBar.lens_separation,
    `CyclicBar.lens_field_bounds,
    `CyclicBar.lens_slicing,
    `CyclicBar.lens_torsion,
    `CyclicBar.lens_reductions,
    `CyclicBar.lens_shuffle,
    `CyclicBar.lens_growth,
    `CyclicBar.lens_dimension_three,
    `CyclicBar.lens_eventual_gap,
    `CyclicBar.lens_quotient_norm,
    `CyclicBar.lens_stabilization,
    `CyclicBar.lens_precisions,
    `CyclicBar.disc_clutching,
    `CyclicBar.disc_orientation,
    `CyclicBar.disc_uniform_support,
    `CyclicBar.disc_eventual_gap,
    `CyclicBar.lens_products,
    `CyclicBar.lens_product_separation,
    `CyclicBar.lens_three_binary,
    `CyclicBar.lens_precision_six]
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
