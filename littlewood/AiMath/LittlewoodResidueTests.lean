module

public import AiMath.LittlewoodLifts

@[expose] public section

namespace AiMath.Littlewood

def signOfFour (z : ZMod 4) : ℤ := sign (decide (z=3))

/-- The factor constant may be either sign. Multiplying a fresh coefficient
by it preserves its fair lift bit, up to a fixed affine shift. -/
theorem normalized_coefficient_affine : ∀ c a u : Bool,
    liftCoefficient true c * liftCoefficient a u =
      liftCoefficient true c * liftCoefficient a false + 2*(bitInt u : ZMod 4) := by decide

theorem coefficient_affine : ∀ a u : Bool,
    liftCoefficient a u = liftCoefficient a false + 2*(bitInt u : ZMod 4) := by decide

/-- Convert the coefficient affine rule modulo four into the sign-bit
rule used by the finite four-bit and two-bit atom estimates. -/
theorem signOfFour_affine : ∀ z : ZMod 4, reduceFour z=1 → ∀ u v : Bool,
    signOfFour (z + 2*((bitInt u : ZMod 4)+(bitInt v : ZMod 4))) =
      sign ((decide (z=3) ^^ u) ^^ v) := by decide

#print axioms normalized_coefficient_affine
#print axioms signOfFour_affine
end AiMath.Littlewood
