module

import Matrices
import Solution
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Imported theorems can appear without bodies through the module interface.
Check every project declaration, including definitions and generated names,
using Lean's axiom summaries. Require all public targets explicitly. -/
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[`MatrixCounting.reducible,
    `MatrixCounting.without_integer_root,
    `MatrixCounting.factor_degrees,
    `MatrixCounting.pure_powers,
    `MatrixCounting.quadratic_ball,
    `MatrixCounting.unique_line,
    `MatrixCounting.exceptional,
    `MatrixCounting.quartic,
    `MatrixCounting.cubic,
    `MatrixCounting.higher]
  let mut checked : Nat := 0
  let mut found : Nat := 0
  for (name, _) in env.constants.toList do
    if (`Matrices).isPrefixOf name || (`MatrixCounting).isPrefixOf name then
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
