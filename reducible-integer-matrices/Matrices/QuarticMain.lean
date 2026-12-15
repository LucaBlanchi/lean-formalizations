module

public import Matrices.QuarticAsymmetric
public import Matrices.CubicMain

@[expose] public section

namespace Matrices
open Polynomial Finset Filter Asymptotics Real
noncomputable section

/-- All but the indicated error have a centered even characteristic polynomial
and the full signed permutation action on the two opposite pairs of roots. -/
theorem quartic_exceptional_remainder (b : Body) (hu : Prescribed.UniformBound 4)
    (ε : ℝ) (he : 0 < ε) :
    (fun T => (exceptionalCount 4 b T : ℝ) - reducibleCount 4 b T - (quarticDihedral b T).card)
      =O[atTop] (fun T : ℝ => T^(12+ε)) := by
  have hn : (fun T => ((quarticNonDihedral b T).card : ℝ)) =O[atTop]
      (fun T : ℝ => T^(12+ε)) := by
    refine (quarticNonDihedral_isBigO hu b).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
      one_mul,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num;linarith)
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) (hn.add (quarticAsymmetric_upper b hu ε he))
  filter_upwards with T
  have hu' := quartic_exceptional_cover b T
  have h₁ := quarticDihedral_le_exceptional b T
  have h₂ := exceptional_decomposition (by decide : 0 < 4) b T
  have hl : (reducibleCount 4 b T : ℝ)+(quarticDihedral b T).card ≤ exceptionalCount 4 b T := by
    exact_mod_cast (show reducibleCount 4 b T+(quarticDihedral b T).card ≤ exceptionalCount 4 b T by omega)
  have hc := (Nat.cast_le (α := ℝ)).mpr hu'
  simp only [Nat.cast_add] at hc
  rw [Real.norm_of_nonneg (by linarith),Real.norm_of_nonneg (by positivity),one_mul]
  linarith

theorem quartic_exceptional_theta (b : Body) (hu : Prescribed.UniformBound 4) :
    (fun T => (exceptionalCount 4 b T : ℝ) - reducibleCount 4 b T)
      =Θ[atTop] (fun T : ℝ => T^13) := by
  have h := quartic_exceptional_remainder b hu 1 (by norm_num)
  rw [show (12:ℝ)+1 = ((13:ℕ):ℝ) by norm_num] at h
  simp only [Real.rpow_natCast] at h
  refine ⟨?_,?_⟩
  · have hh := h.add (quarticDihedral_isTheta hu b).1
    simpa only [Pi.add_def,sub_add_cancel] using hh
  · have he (T : ℝ) : ((exceptionalCount 4 b T - reducibleCount 4 b T : ℕ):ℝ) =
        (exceptionalCount 4 b T:ℝ)-reducibleCount 4 b T :=
      Nat.cast_sub (by rw [exceptional_decomposition (by decide : 0 < 4)];omega)
    simpa only [he] using quartic_exceptional_lower hu b

theorem quartic_exceptional_asymptotic (b : Body) (hu : Prescribed.UniformBound 4) :
    (fun T => (exceptionalCount 4 b T : ℝ) - lineConstant 4 b * T^13 * log T)
      =O[atTop] (fun T : ℝ => T^13) := by
  have h := (quartic_exceptional_theta b hu).1.add (reducibleCount_asymptotic
    (by decide : 3 ≤ 4) b)
  simp only [sub_add_sub_cancel] at h
  exact h

theorem cubic_exceptional_asymptotic (b : Body) (hu : Prescribed.UniformBound 3) :
    (fun T => (exceptionalCount 3 b T : ℝ) - lineConstant 3 b * T^7 * log T)
      =O[atTop] (fun T : ℝ => T^7) := by
  have hh := cubic_exceptional_upper b hu 1 (by norm_num)
  rw [show (6:ℝ)+1 = ((7:ℕ):ℝ) by norm_num] at hh
  simp only [Real.rpow_natCast] at hh
  have h := hh.add (reducibleCount_asymptotic (by decide : 3 ≤ 3) b)
  simp only [sub_add_sub_cancel] at h
  exact h

end
end Matrices
