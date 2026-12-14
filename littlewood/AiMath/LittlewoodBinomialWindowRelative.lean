module

public import AiMath.LittlewoodBinomialRelativeError
public import AiMath.LittlewoodBinomialCentralWindow

@[expose] public section

namespace AiMath.Littlewood

theorem binomial_point_mass_window_relative :
    ∃ M₀ : ℕ,∀ m : ℕ,M₀≤m → ∀ k : Fin (m+1),
      |(m:ℝ)-2*(k.val:ℝ)|≤(m:ℝ)^(9/16:ℝ) →
      |binomialPointMass m k.val/
        (Real.sqrt (2/(Real.pi*(m:ℝ)))*Real.exp (-((m:ℝ)-2*(k.val:ℝ))^2/(2*(m:ℝ))))-1|≤
        8*(1/(m:ℝ)+((m:ℝ)-2*(k.val:ℝ))^4/(m:ℝ)^3) := by
  obtain ⟨M₀,hM⟩ := eventually_binomial_central_window_small
  refine ⟨M₀,?_⟩
  intro m hm k ht
  let u := ((m:ℝ)-2*(k.val:ℝ))/(m:ℝ)
  have huwin : |u|≤(m:ℝ)^(9/16:ℝ)/(m:ℝ) := by
    dsimp [u]
    rw [abs_div]
    have hmabs : |(m:ℝ)|=(m:ℝ) := abs_of_nonneg (Nat.cast_nonneg m)
    rw [hmabs]
    exact div_le_div_of_nonneg_right ht (Nat.cast_nonneg m)
  obtain ⟨hmpos,hu,hsmall⟩ := hM m hm u huwin
  have hmR : (0:ℝ)<m := by exact_mod_cast hmpos
  have hkle : k.val≤m := by omega
  let l := m-k.val
  have hkl : k.val+l=m := by dsimp [l]; omega
  have hMpos : (0:ℝ)<((k.val+l:ℕ):ℝ) := by rw [hkl]; exact hmR
  have hkparam : (k.val:ℝ)=((k.val+l:ℕ):ℝ)*(1-u)/2 := by
    rw [hkl]
    dsimp [u]
    field_simp <;> ring
  have hlparam : (l:ℝ)=((k.val+l:ℕ):ℝ)*(1+u)/2 := by
    rw [hkl]
    have hlcast : (l:ℝ)=(m:ℝ)-(k.val:ℝ) := by dsimp [l]; exact Nat.cast_sub hkle
    rw [hlcast]
    dsimp [u]
    field_simp <;> ring
  have hupos : 0<1-u ∧ 0<1+u := by
    have hh := abs_le.mp hu
    constructor <;> linarith
  have hkR : (0:ℝ)<k.val := by rw [hkparam]; exact div_pos (mul_pos hMpos hupos.1) (by norm_num)
  have hlR : (0:ℝ)<l := by rw [hlparam]; exact div_pos (mul_pos hMpos hupos.2) (by norm_num)
  have hkpos : 0<k.val := by exact_mod_cast hkR
  have hlpos : 0<l := by exact_mod_cast hlR
  have hsmall' : 4*(1/((k.val+l:ℕ):ℝ)+((k.val+l:ℕ):ℝ)*u^4)≤1 := by
    simpa only [hkl] using hsmall
  have hh := binomial_point_mass_relative_error k.val l hkpos hlpos u hkparam hlparam hu hsmall'
  rw [hkl] at hh
  have he : -(m:ℝ)*u^2/2=-((m:ℝ)-2*(k.val:ℝ))^2/(2*(m:ℝ)) := by
    dsimp [u]
    field_simp <;> ring
  have he4 : (m:ℝ)*u^4=((m:ℝ)-2*(k.val:ℝ))^4/(m:ℝ)^3 := by
    dsimp [u]
    field_simp <;> ring
  simpa only [binomialGaussianApprox,he,he4] using hh

#print axioms binomial_point_mass_window_relative
end AiMath.Littlewood
