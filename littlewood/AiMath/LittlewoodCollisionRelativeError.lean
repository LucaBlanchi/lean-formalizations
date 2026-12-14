module

public import AiMath.LittlewoodCollisionAsymptotic

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter Asymptotics
open scoped Classical

/-- Relative-error form of (4.3), keeping its explicit main term. -/
theorem collision_local_limit_relative (d : ℕ) :
    (fun m : ℕ => primeCollisionMass (d+1) m/
      ((1/Real.sqrt ((d:ℝ)+1))*(2/(Real.pi*(m:ℝ)))^((d:ℝ)/2))-1)=O[atTop]
      (fun m : ℕ => (m:ℝ)⁻¹) := by
  let c : ℝ := (2/Real.pi)^((d:ℝ)/2)/Real.sqrt ((d:ℝ)+1)
  have hc : 0<c := by dsimp [c]; positivity
  have hL (m : ℕ) :
      (1/Real.sqrt ((d:ℝ)+1))*(2/(Real.pi*(m:ℝ)))^((d:ℝ)/2)=c*(m:ℝ)^(-((d:ℝ)/2)) := by
    have he : 2/(Real.pi*(m:ℝ))=(2/Real.pi)/(m:ℝ) := by ring
    rw [he,Real.div_rpow (by positivity : (0:ℝ)≤2/Real.pi) (Nat.cast_nonneg m),
      Real.rpow_neg (Nat.cast_nonneg m)]
    dsimp [c]
    ring
  have he := ((collision_local_limit d).mul
    (isBigO_refl (fun m : ℕ => (m:ℝ)^((d:ℝ)/2)) atTop)).const_mul_left (1/c)
  apply he.congr'
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
    have hp : (m:ℝ)^((d:ℝ)/2)≠0 := (Real.rpow_pos_of_pos hm0 _).ne'
    rw [hL,Real.rpow_neg hm0.le]
    field_simp
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
    rw [← Real.rpow_add hm0,show (-(d:ℝ)/2-1)+(d:ℝ)/2= -1 by ring,Real.rpow_neg_one]

#print axioms collision_local_limit_relative
end AiMath.Littlewood
