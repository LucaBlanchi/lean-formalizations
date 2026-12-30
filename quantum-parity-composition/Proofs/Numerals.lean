module
public import Mathlib.Basic.Real.Basic

@[expose] public section
/-- Use one named proof for the numeral 2 in definitions across modules. -/
theorem ParityComposition.twoAtLeastTwo : Nat.AtLeastTwo (1 + 1) := by infer_instance
