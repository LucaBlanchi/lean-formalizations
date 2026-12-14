module

public import AiMath.LittlewoodCyclotomicTail
public import AiMath.LittlewoodLemma31
public import AiMath.LittlewoodTheorem13

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- A pure exponential bound implies the required logarithmic exponential
bound whenever log N≥1. -/
theorem exp_to_logarithmic_scale {a c : ℝ} (hc : 0≤c) (hca : c≤a) (N : ℕ)
    (hlog : 1≤Real.log (N:ℝ)) :
    Real.exp (-a*N)≤Real.exp (-c*N/Real.log (N:ℝ)^4) := by
  have hp : 1≤Real.log (N:ℝ)^4 := one_le_pow₀ hlog
  have hnum : c*N/Real.log (N:ℝ)^4≤a*N :=
    (div_le_self (mul_nonneg hc (Nat.cast_nonneg N)) hp).trans
      (mul_le_mul_of_nonneg_right hca (Nat.cast_nonneg N))
  apply Real.exp_le_exp.mpr
  simpa only [neg_div,neg_mul] using neg_le_neg hnum

/-- Full quantitative first theorem. The bad-event formulation is equivalent
to the stated lower probability for an irreducible noncyclotomic part. The
second bound controls every cyclotomic product divisor, hence in particular
the full cyclotomic part with multiplicity. -/
theorem theorem_11 : ∃ c C : ℝ, 0<c ∧ 0<C ∧
    (∀ N : ℕ, 2≤N → uniformProbability (fun v : Fin N → Bool =>
      ¬HasSignIrreducibleNoncyclotomicPartBelow N (signPolynomial v)) ≤
        C*Real.exp (-c*N/Real.log (N:ℝ)^4)) ∧
    (∀ N L : ℕ, uniformProbability (fun v : Fin N → Bool =>
      HasLargeCyclotomicProductDivisor L (signPolynomial v))≤C*Real.exp (-c*L)) := by
  obtain ⟨c₁,C₁,hc₁,hC₁,hcomp⟩ := integral_competitor_exponential_probability
  obtain ⟨c₂,C₂,hc₂,hC₂,hrec⟩ := lemma_31
  let c : ℝ := min c₁ (min c₂ (1/3))
  have hc : 0<c := lt_min hc₁ (lt_min hc₂ (by norm_num))
  have hc₁le : c≤c₁ := min_le_left _ _
  have hc₂le : c≤c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hc₃le : c≤1/3 := (min_le_right _ _).trans (min_le_right _ _)
  have hK := cyclotomicCountConstant_pos
  let A : ℝ := C₁+C₂+3*cyclotomicCountConstant
  have hA : 0<A := by dsimp [A]; positivity
  let e₂ := Real.exp (c*2/Real.log (2:ℝ)^4)
  let e₃ := Real.exp (c*3/Real.log (3:ℝ)^4)
  let C := A+e₂+e₃
  have he₂ : 0<e₂ := Real.exp_pos _
  have he₃ : 0<e₃ := Real.exp_pos _
  have hC : 0<C := by dsimp only [C]; linarith
  have hAC : A≤C := by dsimp only [C]; linarith
  have he₂C : e₂≤C := by dsimp only [C]; linarith
  have he₃C : e₃≤C := by dsimp only [C]; linarith
  have hKC : 3*cyclotomicCountConstant≤C := by dsimp only [A] at hAC; linarith
  refine ⟨c,C,hc,hC,?_,?_⟩
  · intro N hN
    by_cases hN4 : 4≤N
    · have hlog4 : 1≤Real.log (4:ℝ) := by
        have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
        have he : Real.log (4:ℝ)=2*Real.log (2:ℝ) := by
          rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
          norm_num
        norm_num at hl
        linarith
      have hlog : 1≤Real.log (N:ℝ) := hlog4.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN4))
      have hr₁ := exp_to_logarithmic_scale hc.le hc₁le N hlog
      have hr₃ := exp_to_logarithmic_scale hc.le hc₃le N hlog
      have hr₂ : Real.exp (-c₂*N/Real.log (N:ℝ)^4)≤Real.exp (-c*N/Real.log (N:ℝ)^4) := by
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (neg_le_neg hc₂le) (Nat.cast_nonneg N)) (by positivity)
      calc
        _ ≤ uniformProbability (fun v : Fin N → Bool => HasIntegralCompetitor N (signPolynomial v))+
            uniformProbability (fun v : Fin N → Bool => HasSignedNoncyclotomicReciprocalDivisor (signPolynomial v))+
            uniformProbability (fun v : Fin N → Bool => HasLargeCyclotomicProductDivisor N (signPolynomial v)) :=
          sign_bad_remainder_probability_le N N (le_refl _)
        _ ≤ C₁*Real.exp (-c₁*N)+C₂*Real.exp (-c₂*N/Real.log (N:ℝ)^4)+
            (3*cyclotomicCountConstant)*Real.exp (-(N:ℝ)/3) :=
          add_le_add (add_le_add (hcomp N) (hrec N (by omega))) (cyclotomic_product_degree_tail_bound N N)
        _ ≤ C₁*Real.exp (-c*N/Real.log (N:ℝ)^4)+C₂*Real.exp (-c*N/Real.log (N:ℝ)^4)+
            (3*cyclotomicCountConstant)*Real.exp (-c*N/Real.log (N:ℝ)^4) := by
          apply add_le_add
          · exact add_le_add (mul_le_mul_of_nonneg_left hr₁ hC₁.le) (mul_le_mul_of_nonneg_left hr₂ hC₂.le)
          · apply mul_le_mul_of_nonneg_left _ (by positivity)
            simpa only [neg_mul,one_div_mul_eq_div,neg_div] using hr₃
        _ = A*Real.exp (-c*N/Real.log (N:ℝ)^4) := by dsimp [A]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hAC (Real.exp_pos _).le
    · have hn : N=2 ∨ N=3 := by omega
      rcases hn with rfl | rfl
      · apply (uniformProbability_le_one _).trans
        calc
          1 = e₂*Real.exp (-c*2/Real.log (2:ℝ)^4) := by
            dsimp [e₂]
            rw [← Real.exp_add]
            convert Real.exp_zero.symm using 1 <;> congr 1 <;> ring
          _ ≤ _ := mul_le_mul_of_nonneg_right he₂C (Real.exp_pos _).le
      · apply (uniformProbability_le_one _).trans
        calc
          1 = e₃*Real.exp (-c*3/Real.log (3:ℝ)^4) := by
            dsimp [e₃]
            rw [← Real.exp_add]
            convert Real.exp_zero.symm using 1 <;> congr 1 <;> ring
          _ ≤ _ := mul_le_mul_of_nonneg_right he₃C (Real.exp_pos _).le
  · intro N L
    apply (cyclotomic_product_degree_tail_bound N L).trans
    have he : Real.exp (-(L:ℝ)/3)≤Real.exp (-c*L) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hc₃le (Nat.cast_nonneg L)
      nlinarith
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans
      (mul_le_mul_of_nonneg_right hKC (Real.exp_pos _).le)

#print axioms theorem_11
end AiMath.Littlewood
