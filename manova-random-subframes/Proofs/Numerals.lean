module

public import Mathlib.Basic.Real.Basic

@[expose] public section
namespace ManovaMoments

-- Named witnesses keep numeral instances identical across independent modules.
theorem twoAtLeastTwo : Nat.AtLeastTwo (1 + 1) := by infer_instance
theorem threeAtLeastTwo : Nat.AtLeastTwo (2 + 1) := by infer_instance
theorem eightAtLeastTwo : Nat.AtLeastTwo (7 + 1) := by infer_instance
theorem twentyOneAtLeastTwo : Nat.AtLeastTwo (20 + 1) := by infer_instance

end ManovaMoments
