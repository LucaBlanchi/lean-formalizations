module

public import AiMath.LittlewoodLifts
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

noncomputable def lowLift {d : ℕ} (a u : Fin d → Bool) : (ZMod 4)[X] :=
  C ((liftPolynomial a u).coeff 0) * liftPolynomial a u

noncomputable def highLift {d : ℕ} (a u : Fin d → Bool) : (ZMod 4)[X] :=
  reflect d (liftPolynomial a u)

theorem liftCoefficient_toggle : ∀ a u : Bool,
    liftCoefficient a (!u) = liftCoefficient a u + 2 := by decide

theorem oddLift_square : ∀ u : Bool, liftCoefficient true u ^ 2 = 1 := by decide

theorem oddLift_mul_two : ∀ u : Bool, liftCoefficient true u * 2 = 2 := by decide

theorem lowLift_constant {d : ℕ} (a u : Fin d → Bool) (hd : 0 < d)
    (ha : a ⟨0,hd⟩=true) : (lowLift a u).coeff 0=1 := by
  rw [lowLift, coeff_C_mul, liftPolynomial_coeff_low _ _ _ hd, ha]
  simpa [pow_two] using oddLift_square (u ⟨0,hd⟩)

theorem highLift_coeff {d : ℕ} (a u : Fin d → Bool) {j : ℕ} (hj : j ≤ d) :
    (highLift a u).coeff j = (liftPolynomial a u).coeff (d-j) := by
  rw [highLift, coeff_reflect, revAt_le hj]

theorem highLift_constant {d : ℕ} (a u : Fin d → Bool) :
    (highLift a u).coeff 0=1 := by
  rw [highLift_coeff _ _ (Nat.zero_le d)]
  simp [liftPolynomial_coeff_high _ _ _ (le_refl d)]

/-- Updating an internal lift bit leaves the constant coefficient fixed. -/
theorem lowLift_toggle {d : ℕ} (a u : Fin d → Bool) (j : Fin d)
    (hj : 0 < j.val) (ha : a ⟨0,by omega⟩=true) :
    (lowLift a (Function.update u j (!u j))).coeff j.val =
      (lowLift a u).coeff j.val + 2 := by
  have hzero : (⟨0,by omega⟩ : Fin d) ≠ j := by
    intro h
    have hz : (0 : ℕ) = j.val := by simpa using congrArg Fin.val h
    omega
  simp only [lowLift, coeff_C_mul, liftPolynomial_coeff_low _ _ _ j.isLt,
    liftPolynomial_coeff_low _ _ _ (show 0 < d by omega)]
  simp only [Function.update_self, Function.update_of_ne hzero, ha]
  rw [liftCoefficient_toggle, mul_add, oddLift_mul_two]

/-- A toggle at coefficient d-j toggles the coefficient at index j of the
high-end normalized factor. -/
theorem highLift_toggle {d : ℕ} (a u : Fin d → Bool) {j : ℕ}
    (hj : 0 < j) (hjd : j ≤ d) :
    (highLift a (Function.update u ⟨d-j,by omega⟩ (!u ⟨d-j,by omega⟩))).coeff j =
      (highLift a u).coeff j+2 := by
  rw [highLift_coeff _ _ hjd, highLift_coeff _ _ hjd]
  simp only [liftPolynomial_coeff_low _ _ _ (show d-j < d by omega), Function.update_self]
  exact liftCoefficient_toggle _ _

#print axioms lowLift_constant
#print axioms highLift_constant
#print axioms lowLift_toggle
#print axioms highLift_toggle
end AiMath.Littlewood
