module

public import AiMath.LittlewoodModel
public import AiMath.LittlewoodNormalizedLifts
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

/-- Factor constants really are signs; this is derived from the sampled
polynomial rather than added as an extra restriction on the factors. -/
theorem factor_constant_signs (P A B : ℤ[X]) (hp : P.coeff 0=1 ∨ P.coeff 0= -1)
    (hab : A*B=P) :
    (A.coeff 0=1 ∨ A.coeff 0= -1) ∧ (B.coeff 0=1 ∨ B.coeff 0= -1) := by
  have h : A.coeff 0*B.coeff 0=P.coeff 0 := by
    rw [← mul_coeff_zero, hab]
  rcases hp with hp | hp
  · rw [hp] at h
    exact ⟨Int.eq_one_or_neg_one_of_mul_eq_one h,
      Int.eq_one_or_neg_one_of_mul_eq_one (by simpa [mul_comm] using h)⟩
  · rw [hp] at h
    exact ⟨Int.eq_one_or_neg_one_of_mul_eq_neg_one h,
      Int.eq_one_or_neg_one_of_mul_eq_neg_one (by simpa [mul_comm] using h)⟩

/-- Sign constants force the constant coefficient of each binary reduction
to be one, which is the hypothesis used by lowLift_constant. -/
theorem reduction_constant_one {d : ℕ} (a : Fin d → Bool) (A : ℤ[X]) (hd : 0 < d)
    (ha : A.coeff 0=1 ∨ A.coeff 0= -1)
    (hred : ∀ i : Fin d, (A.coeff i.val : ZMod 2) = (bitInt (a i) : ZMod 2)) :
    a ⟨0,hd⟩=true := by
  have h := hred ⟨0,hd⟩
  rcases ha with ha | ha
  · rw [ha] at h
    cases hx : a ⟨0,hd⟩ <;> simp [hx,bitInt] at *
  · rw [ha] at h
    cases hx : a ⟨0,hd⟩
    · simp [hx,bitInt] at h
    · rfl

/-- The low normalized factor in the lift model is the reduction of the
actual integer low normalized factor. -/
theorem lowLift_of_integral {d : ℕ} (a u : Fin d → Bool) (A : ℤ[X])
    (h : liftPolynomial a u = A.map (Int.castRingHom (ZMod 4))) :
    lowLift a u = (C (A.coeff 0)*A).map (Int.castRingHom (ZMod 4)) := by
  rw [lowLift, h, coeff_map, Polynomial.map_mul, Polynomial.map_C]

/-- Ambient reversal at the actual degree commutes with coefficient reduction. -/
theorem highLift_of_integral {d : ℕ} (a u : Fin d → Bool) (A : ℤ[X])
    (hd : A.natDegree=d)
    (h : liftPolynomial a u = A.map (Int.castRingHom (ZMod 4))) :
    highLift a u = A.reverse.map (Int.castRingHom (ZMod 4)) := by
  rw [highLift, h, reflect_map, ← hd]
  rfl

#print axioms factor_constant_signs
#print axioms reduction_constant_one
#print axioms lowLift_of_integral
#print axioms highLift_of_integral
end AiMath.Littlewood
