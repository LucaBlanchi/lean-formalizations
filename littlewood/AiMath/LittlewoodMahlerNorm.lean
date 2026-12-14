module

public import AiMath.LittlewoodWindowNorm
public import Mathlib.Analysis.Polynomial.MahlerMeasure

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped BigOperators

/-- Coefficientwise compatibility of the integer squared norm with the
complex coefficient norm used by Mathlib's Mahler-measure inequality. -/
theorem int_map_square_sum (p : ℤ[X]) :
    (∑ i ∈ (p.map (Int.castRingHom ℂ)).support,
      ‖(p.map (Int.castRingHom ℂ)).coeff i‖^2) =
      ((∑ i ∈ p.support, p.coeff i^2 : ℤ) : ℝ) := by
  rw [support_map_of_injective p (Int.castRingHom ℂ).injective_int]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_map]
  change ‖(p.coeff i : ℂ)‖^2=(p.coeff i : ℝ)^2
  rw [Complex.norm_intCast,sq_abs]

/-- Landau's inequality in the integer-coefficient convention of the paper. -/
theorem int_mahler_le_sqrt_square_sum (p : ℤ[X]) :
    (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤
      Real.sqrt (((∑ i ∈ p.support, p.coeff i^2 : ℤ) : ℝ)) := by
  have h := (p.map (Int.castRingHom ℂ)).mahlerMeasure_le_sqrt_sum_sq_norm_coeff
  rwa [int_map_square_sum] at h

theorem int_mahler_le_two_sqrt (p : ℤ[X]) (N : ℕ)
    (hp : (∑ i ∈ p.support, p.coeff i^2)≤4*(N+1:ℤ)) :
    (p.map (Int.castRingHom ℂ)).mahlerMeasure≤2*Real.sqrt (N+1:ℝ) := by
  have hnorm : ((∑ i ∈ p.support, p.coeff i^2 : ℤ) : ℝ)≤4*(N+1:ℝ) := by
    exact_mod_cast hp
  calc
    _ ≤ Real.sqrt (((∑ i ∈ p.support, p.coeff i^2 : ℤ) : ℝ)) := int_mahler_le_sqrt_square_sum p
    _ ≤ Real.sqrt (4*(N+1:ℝ)) := Real.sqrt_le_sqrt hnorm
    _ = _ := by rw [Real.sqrt_mul (by norm_num)]; norm_num

#print axioms int_mahler_le_two_sqrt
end AiMath.Littlewood
