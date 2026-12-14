module

public import AiMath.LittlewoodLifts

@[expose] public section

namespace AiMath.Littlewood

/-- The upper of the two binary digits of a residue modulo four. -/
def upperBitFour (z : ZMod 4) : Bool := decide (z=2 ∨ z=3)

theorem upperBitFour_liftCoefficient : ∀ a u : Bool,
    upperBitFour (liftCoefficient a u)=u := by decide

/-- Parity and upper bit together determine the residue. -/
theorem residue_four_determined : ∀ z w : ZMod 4,
    reduceFour z=reduceFour w → upperBitFour z=upperBitFour w → z=w := by decide

theorem upperBitFour_even : ∀ z : ZMod 4, reduceFour z=0 →
    (upperBitFour z=true ↔ z=2) := by decide

theorem odd_lift_coefficient_isUnit (u : Bool) : IsUnit (liftCoefficient true u) := by
  apply isUnit_iff_dvd_one.mpr
  refine ⟨liftCoefficient true u,?_⟩
  cases u <;> decide

#print axioms residue_four_determined
#print axioms odd_lift_coefficient_isUnit
end AiMath.Littlewood
