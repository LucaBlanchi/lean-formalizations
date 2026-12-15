module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section


namespace Matrices
open Polynomial Finset

variable {n : ℕ} {T : ℝ} {A : Matrix (Fin n) (Fin n) ℤ} {f : ℤ[X]}

/-- Gershgorin bounds all complex roots of every factor by the largest row sum. -/
theorem factor_root_bound (hA : ∀ i j, |(A i j : ℝ)| ≤ T) (hf : f ∣ A.charpoly)
    (z : ℂ) (hz : z ∈ (f.map (Int.castRingHom ℂ)).roots) : ‖z‖ ≤ n * T := by
  let B := A.map (Int.castRingHom ℂ)
  have he : Module.End.HasEigenvalue B.toLin' z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
      show B.charpoly = _ from A.charpoly_map (Int.castRingHom ℂ)]
    exact (isRoot_of_mem_roots hz).dvd (Polynomial.map_dvd _ hf)
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball he
  rw [mem_closedBall_iff_norm] at hi
  calc
    ‖z‖ ≤ ‖z - B i i‖ + ‖B i i‖ := norm_le_norm_sub_add _ _
    _ ≤ (∑ j ∈ univ.erase i, ‖B i j‖) + ‖B i i‖ := add_le_add_left hi _
    _ = ∑ j, ‖B i j‖ := sum_erase_add _ _ (mem_univ i)
    _ ≤ ∑ _ : Fin n, T := sum_le_sum fun j _ => by
      change ‖(A i j : ℂ)‖ ≤ _
      rw [Complex.norm_intCast]
      exact hA i j
    _ = _ := by simp

theorem factor_coefficient_choose (hA : ∀ i j, |(A i j : ℝ)| ≤ T) (hm : f.Monic)
    (hf : f ∣ A.charpoly) (k : ℕ) :
    |(f.coeff k : ℝ)| ≤ (n * T) ^ (f.natDegree - k) * f.natDegree.choose k := by
  have he := coeff_le_of_roots_le k hm (IsAlgClosed.splits _) (factor_root_bound hA hf)
  rw [coeff_map, Int.coe_castRingHom, Complex.norm_intCast] at he
  exact he

theorem factor_coefficient_bound (hT : 0 ≤ T) (hA : ∀ i j, |(A i j : ℝ)| ≤ T)
    (hm : f.Monic) (hf : f ∣ A.charpoly) (k : ℕ) :
    |(f.coeff k : ℝ)| ≤ (2 * max 1 (n : ℝ)) ^ n * T ^ (f.natDegree - k) := by
  have hd : f.natDegree ≤ n := by
    simpa using natDegree_le_of_dvd hf A.charpoly_monic.ne_zero
  have hc : (f.natDegree.choose k : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Nat.choose_le_two_pow f.natDegree k).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
  have hn : (n : ℝ) ^ (f.natDegree - k) ≤ (max 1 (n : ℝ)) ^ n :=
    (pow_le_pow_left₀ (Nat.cast_nonneg n) (le_max_right 1 _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) ((Nat.sub_le _ _).trans hd))
  refine (factor_coefficient_choose hA hm hf k).trans ?_
  rw [mul_pow, mul_comm _ (f.natDegree.choose k : ℝ), ← mul_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hc hn (by positivity) (by positivity)) (by positivity)

end Matrices
