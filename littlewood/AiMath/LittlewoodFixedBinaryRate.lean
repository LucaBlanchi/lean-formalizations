module

public import AiMath.LittlewoodNonsparseBranchBounds

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

namespace UniformBranchParameters
variable {σ : ℝ} (p : UniformBranchParameters σ)

/-- All three branches give a single rate on the original product lift
space, uniformly over every ordered pair of binary reductions. -/
theorem nonsparse_lift_rate {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool)
    (hd : 0<d) (he : 0<e) (horder : d≤e)
    (hab : binaryPolynomial a*binaryPolynomial b=allOnes (d+e))
    (hα : 16≤p.alpha*((d+e:ℕ):ℝ)) (hη : 2≤p.eta*((d+e:ℕ):ℝ)) :
    uniformProbability (fun z : (Fin d → Bool) × (Fin e → Bool) =>
      HasNonsparseCompanionAbove a z.1 b z.2 ⌊σ*((d+e:ℕ):ℝ)⌋₊) ≤
        Real.exp (-min p.alpha p.delta*((d+e:ℕ):ℝ)/32) := by
  by_cases hE : p.delta*((d+e:ℕ):ℝ)≤companionEvenCount a b
  · apply le_trans (uniformProbability_mono (fun z hz =>
      nonsparse_companion_is_sign_factorization a z.1 b z.2 _ hz))
    apply (sign_factorization_probability_of_many_even a b hd he hab p.delta hE).trans
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_right p.alpha p.delta) (Nat.cast_nonneg (d+e))
    nlinarith
  · have hElow : (companionEvenCount a b:ℝ)<p.delta*((d+e:ℕ):ℝ) := lt_of_not_ge hE
    have hmin := mul_le_mul_of_nonneg_right (min_le_left p.alpha p.delta) (Nat.cast_nonneg (d+e))
    suffices hrate : uniformProbability (fun z : (Fin d → Bool) × (Fin e → Bool) =>
        HasNonsparseCompanionAbove a z.1 b z.2 ⌊σ*((d+e:ℕ):ℝ)⌋₊) ≤
          Real.exp (-p.alpha*((d+e:ℕ):ℝ)/32) by
      apply hrate.trans
      apply Real.exp_le_exp.mpr
      nlinarith
    by_cases hsmall : (d:ℝ)<p.alpha*((d+e:ℕ):ℝ)
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt he)
      exact p.small_nonsparse_lift_rate d k hd horder a b hab hα hη hsmall hElow
    · have hlarge : p.alpha*((d+e:ℕ):ℝ)≤d := le_of_not_gt hsmall
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hd)
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt he)
      exact p.dense_nonsparse_lift_rate n k (by omega) a b hab hα hη hlarge hElow

/-- The uniform rate for every fixed binary family in the actual sign model.
Impossible factor degree orders give the empty event. -/
theorem fixed_binary_nonsparse_rate (N : ℕ) (F : BinaryFactorization (allOnes N))
    (hα : 16≤p.alpha*N) (hη : 2≤p.eta*N) :
    uniformProbability (fun v : Fin N → Bool => HasFixedBinaryCompanion F v ∧
      ¬HasSparseLargeDivisor N ⌊σ*N⌋₊ (signPolynomial v)) ≤
        Real.exp (-min p.alpha p.delta*N/32) := by
  by_cases hdegrees : 0<F.val.1.natDegree ∧ 0<F.val.2.natDegree ∧
      F.val.1.natDegree≤F.val.2.natDegree
  · obtain ⟨d,e,a,b,hsum,ha,hb⟩ := binary_factorization_word_data F
    subst N
    have hd : 0<d := by simpa only [← ha,binaryPolynomial_natDegree] using hdegrees.1
    have he : 0<e := by simpa only [← hb,binaryPolynomial_natDegree] using hdegrees.2.1
    have horder : d≤e := by
      simpa only [← ha,← hb,binaryPolynomial_natDegree] using hdegrees.2.2
    have hab : binaryPolynomial a*binaryPolynomial b=allOnes (d+e) := by
      rw [ha,hb]; exact F.property.2.2
    apply (fixed_binary_nonsparse_probability_le_lifts a b F ha hb ⌊σ*((d+e:ℕ):ℝ)⌋₊).trans
    exact p.nonsparse_lift_rate a b hd he horder hab hα hη
  · calc
      _ ≤ uniformProbability (fun _ : Fin N → Bool => False) := by
        apply uniformProbability_mono
        intro v hv
        exact hdegrees (fixed_binary_companion_degree_constraints F v hv.1)
      _ = 0 := uniformProbability_false
      _ ≤ _ := (Real.exp_pos _).le

end UniformBranchParameters
#print axioms UniformBranchParameters.fixed_binary_nonsparse_rate
end AiMath.Littlewood
