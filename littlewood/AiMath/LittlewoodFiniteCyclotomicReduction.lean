module

public import AiMath.LittlewoodQualitativeIrreducibility
public import AiMath.LittlewoodCyclotomicPolynomialTail

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter Asymptotics
open scoped Classical

/-- The finite set retained at a fixed degree threshold. -/
def HasLowDegreeCyclotomicDivisor (D : ℕ) (p : ℤ[X]) : Prop :=
  ∃ k,0<k ∧ k.totient<D ∧ cyclotomic k ℤ ∣ p

theorem sign_reducible_of_low_cyclotomic {N D : ℕ} (w : Fin N → Bool) (hD : D≤N)
    (hd : HasLowDegreeCyclotomicDivisor D (signPolynomial w)) : ReducibleOverRat (signPolynomial w) := by
  apply (monic_reducibleOverRat_iff (signPolynomial_monic w)).mpr
  intro hi
  obtain ⟨k,hk,hdeg,hdiv⟩ := hd
  rcases hi.dvd_iff.mp hdiv with hu | ha
  · have hz := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_cyclotomic] at hz
    have := Nat.totient_pos.mpr hk
    omega
  · have hle := natDegree_le_of_dvd ha.dvd (cyclotomic_ne_zero k ℤ)
    rw [signPolynomial_natDegree,natDegree_cyclotomic] at hle
    omega

theorem sign_reducible_sub_low_probability_eq {N D : ℕ} (hD : D≤N) :
    signProbability N ReducibleOverRat-signProbability N (HasLowDegreeCyclotomicDivisor D)=
      signProbability N (fun p => ReducibleOverRat p ∧ ¬HasLowDegreeCyclotomicDivisor D p) := by
  apply uniformProbability_sub_of_imp
  intro w hw
  exact sign_reducible_of_low_cyclotomic w hD hw

/-- Theorem 1.1 makes reducibility without cyclotomic factors smaller than
every prescribed power. The logarithmic exponential is compared explicitly
with exp(-A log N). -/
theorem signProbability_noncyclotomic_reducible_isBigO (A : ℝ) :
    (fun N : ℕ => signProbability N (fun p => ReducibleOverRat p ∧ ¬HasCyclotomicDivisor p))=O[atTop]
      (fun N : ℕ => (N:ℝ)^(-A)) := by
  obtain ⟨c,C,hc,hC,hmain,_⟩ := theorem_11
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop 2,eventually_log_pow_le_nat_div_log_pow A hc 1 4] with N hN hdom
  have hn0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have he : Real.exp (-c*N/Real.log (N:ℝ)^4)≤(N:ℝ)^(-A) := by
    rw [Real.rpow_def_of_pos hn0]
    apply Real.exp_le_exp.mpr
    simp only [pow_one] at hdom
    have h := neg_le_neg hdom
    convert h using 1 <;> ring
  have hp := signProbability_nonneg N (fun p => ReducibleOverRat p ∧ ¬HasCyclotomicDivisor p)
  have hg : (0:ℝ)≤(N:ℝ)^(-A) := Real.rpow_nonneg hn0.le _
  simp only [Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg hg]
  calc
    _ ≤ uniformProbability (fun w : Fin N → Bool => ¬HasSignIrreducibleNoncyclotomicPartBelow N (signPolynomial w)) := by
      apply uniformProbability_mono
      rintro w ⟨hred,hcyc⟩ hgood
      exact ((monic_reducibleOverRat_iff (signPolynomial_monic w)).mp hred)
        (irreducible_of_good_remainder_of_no_cyclotomic hgood hcyc)
    _ ≤ C*Real.exp (-c*N/Real.log (N:ℝ)^4) := hmain N hN
    _ ≤ _ := mul_le_mul_of_nonneg_left he hC.le

theorem sign_reducible_sub_low_probability_le {N D : ℕ} (hD : D≤N) :
    signProbability N ReducibleOverRat-signProbability N (HasLowDegreeCyclotomicDivisor D)≤
      signProbability N (fun p => ReducibleOverRat p ∧ ¬HasCyclotomicDivisor p)+
      signProbability N (fun p => ∃ k,D≤k.totient ∧ cyclotomic k ℤ ∣ p) := by
  rw [sign_reducible_sub_low_probability_eq hD]
  apply (show signProbability N (fun p => ReducibleOverRat p ∧ ¬HasLowDegreeCyclotomicDivisor D p)≤
    signProbability N (fun p => (ReducibleOverRat p ∧ ¬HasCyclotomicDivisor p) ∨
      (∃ k,D≤k.totient ∧ cyclotomic k ℤ ∣ p)) from uniformProbability_mono (by
        rintro w ⟨hred,hlow⟩
        by_cases hc : HasCyclotomicDivisor (signPolynomial w)
        · obtain ⟨k,hk,hd⟩ := hc
          right
          refine ⟨k,?_,hd⟩
          by_contra hn
          exact hlow ⟨k,hk,by omega,hd⟩
        · exact Or.inl ⟨hred,hc⟩)).trans
  exact signProbability_or_le_add N _ _

/-- Reducibility is approximated by a fixed finite cyclotomic union to the
full half-integer precision of the degree cutoff. -/
theorem signProbability_reducible_finite_cyclotomic_approximation (D : ℕ) (hD : 1≤D) :
    (fun N : ℕ => signProbability N ReducibleOverRat-signProbability N (HasLowDegreeCyclotomicDivisor D))=O[atTop]
      (fun N : ℕ => (N:ℝ)^(-(D:ℝ)/2)) := by
  have hnon := signProbability_noncyclotomic_reducible_isBigO ((D:ℝ)/2)
  simp only [← neg_div] at hnon
  have htail := signProbability_cyclotomic_degree_tail_half_isBigO D hD
  have h := hnon.add htail
  apply (IsBigO.of_norm_eventuallyLE ?_).trans h
  filter_upwards [eventually_ge_atTop D] with N hDN
  have h₀ : 0≤signProbability N ReducibleOverRat-signProbability N (HasLowDegreeCyclotomicDivisor D) := by
    rw [sign_reducible_sub_low_probability_eq hDN]
    exact signProbability_nonneg N _
  have hs₀ := add_nonneg (signProbability_nonneg N (fun p => ReducibleOverRat p ∧ ¬HasCyclotomicDivisor p))
    (signProbability_nonneg N (fun p => ∃ k,D≤k.totient ∧ cyclotomic k ℤ ∣ p))
  simpa only [Real.norm_eq_abs,abs_of_nonneg h₀,abs_of_nonneg hs₀] using sign_reducible_sub_low_probability_le hDN

#print axioms signProbability_reducible_finite_cyclotomic_approximation
end AiMath.Littlewood
