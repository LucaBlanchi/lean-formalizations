module

public import AiMath.LittlewoodBinomialWindowRelative
public import AiMath.LittlewoodIntegerBinomialTail

@[expose] public section

namespace AiMath.Littlewood

theorem signSumValue_exists_of_parity {m : ℕ} {t : ℤ}
    (hbound : |(t:ℝ)|≤(m:ℝ)) (hparity : Even ((m:ℤ)-t)) :
    ∃ k : Fin (m+1),signSumValue m k=t := by
  have hb : |t|≤(m:ℤ) := by exact_mod_cast hbound
  obtain ⟨r,hr⟩ := hparity
  have ht := abs_le.mp hb
  have hr0 : 0≤r := by omega
  have hrm : r≤(m:ℤ) := by omega
  let k : Fin (m+1) := ⟨r.toNat,by omega⟩
  refine ⟨k,?_⟩
  dsimp [signSumValue,k]
  omega

/-- The literal uniform pointwise approximation after (4.3), for the
actual integer-indexed sign-sum atom b_m(t). Its relative error has the
absolute constant 8, with one degree threshold chosen before t. -/
theorem uniform_binomial_central_approximation :
    ∃ M₀ : ℕ,∀ m : ℕ,M₀≤m → ∀ t : ℤ,Even ((m:ℤ)-t) →
      |(t:ℝ)|≤(m:ℝ)^(9/16:ℝ) →
      |signSumAtom m t/
        (Real.sqrt (2/(Real.pi*(m:ℝ)))*Real.exp (-(t:ℝ)^2/(2*(m:ℝ))))-1|≤
        (8/(m:ℝ))*(1+|(t:ℝ)|^4/(m:ℝ)^2) := by
  obtain ⟨M₀,hM⟩ := binomial_point_mass_window_relative
  refine ⟨max M₀ 1,?_⟩
  intro m hm t hparity hwindow
  have hm1 : 1≤m := (Nat.le_max_right _ _).trans hm
  have hmR1 : (1:ℝ)≤m := by exact_mod_cast hm1
  have hmR : (0:ℝ)<m := by linarith
  have hp : (m:ℝ)^(9/16:ℝ)≤(m:ℝ) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hmR1 (by norm_num : (9/16:ℝ)≤1)
    simpa only [Real.rpow_one] using hh
  obtain ⟨k,hkt⟩ := signSumValue_exists_of_parity (hwindow.trans hp) hparity
  have hktR : (m:ℝ)-2*(k.val:ℝ)=(t:ℝ) := by
    have hh := hkt
    dsimp [signSumValue] at hh
    exact_mod_cast hh
  have hAtom : signSumAtom m t=binomialPointMass m k.val := by
    rw [← hkt,signSumAtom_value]
    rfl
  have hwindow' : |(m:ℝ)-2*(k.val:ℝ)|≤(m:ℝ)^(9/16:ℝ) := by rw [hktR]; exact hwindow
  have hh := hM m ((Nat.le_max_left _ _).trans hm) k hwindow'
  rw [← hAtom,hktR] at hh
  have habs : |(t:ℝ)|^4=(t:ℝ)^4 := by
    simp only [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs]
  have he : 8*(1/(m:ℝ)+(t:ℝ)^4/(m:ℝ)^3)=
      (8/(m:ℝ))*(1+|(t:ℝ)|^4/(m:ℝ)^2) := by
    rw [habs]
    field_simp <;> ring
  rw [he] at hh
  exact hh

#print axioms uniform_binomial_central_approximation
end AiMath.Littlewood
