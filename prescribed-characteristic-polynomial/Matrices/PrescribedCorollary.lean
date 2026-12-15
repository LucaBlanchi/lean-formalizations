module

public import Matrices.PrescribedRepeated
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace Matrices.Prescribed
open Filter Finset

/-- Corollary 2. For every ε the two counting functions lie between
T^(n²−2n+2−ε) and T^(n²−2n+2+ε), eventually. -/
theorem UniformBound.repeated_asymptotic {n : ℕ} (u : UniformBound n) (hn : 2 ≤ n)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      T^((n:ℝ)^2-2*n+2-ε) ≤ ((boxWith n T defective).card:ℝ) ∧
      (boxWith n T defective).card ≤ (boxWith n T repeated).card ∧
      ((boxWith n T repeated).card:ℝ) ≤ T^((n:ℝ)^2-2*n+2+ε) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  let d := m*(m+2)+2
  have hd : ((m+2:ℕ):ℝ)^2-2*((m+2:ℕ):ℝ)+2 = (d:ℝ) := by unfold d;push_cast;ring
  obtain ⟨C,hC,h⟩ := repeated_upper u (half_pos he)
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop ((2:ℝ)^d)),
    (tendsto_rpow_atTop (half_pos he)).eventually (eventually_ge_atTop C)] with T ht hε hε'
  have ht' : 0 < T := by linarith
  rw [hd]
  refine ⟨le_trans ?_ (jordanTop_lower m ht),card_le_card ?_,(h ht).trans ?_⟩
  · rw [Real.rpow_sub ht',Real.rpow_natCast,div_pow]
    exact div_le_div_of_nonneg_left (pow_nonneg ht'.le _) (by positivity) hε
  · intro A hA
    obtain ⟨ha,hb⟩ := mem_boxWith.mp hA
    exact mem_boxWith.mpr ⟨ha,defective_repeated hb⟩
  · rw [hd,show (d:ℝ)+ε = ε/2 + ((d:ℝ)+ε/2) by ring,Real.rpow_add ht' (ε/2)]
    exact mul_le_mul_of_nonneg_right hε' (by positivity)

end Matrices.Prescribed
