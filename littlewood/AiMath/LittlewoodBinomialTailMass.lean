module

public import AiMath.LittlewoodSignSumTail
public import AiMath.LittlewoodPrimeCollisionProbability

@[expose] public section

namespace AiMath.Littlewood
open OdlyzkoPoonen Polynomial
open scoped BigOperators Classical

noncomputable def binomialSignTailMass (ell m : ℕ) (T : ℝ) : ℝ :=
  ∑ k : Fin (m+1),if T≤|(m:ℝ)-2*(k.val:ℝ)| then
    ((m.choose k.val:ℝ)/(2:ℝ)^m)^ell else 0

theorem wordRealSignSum_eq_true_count {m : ℕ} (w : Fin m → Bool) :
    wordRealSignSum w=(m:ℝ)-2*(trueBitCount w:ℝ) := by
  have hi : (∑ i,sign (w i))=(m:ℤ)-2*(trueBitCount w:ℤ) := by
    simpa only [fullSignPolynomial,ofFn_eq_sum_monomial,eval_finsetSum,
      eval_monomial,one_pow,mul_one] using fullSignPolynomial_eval_one w
  dsimp only [wordRealSignSum]
  exact_mod_cast hi

/-- Exact binomial-tail identity for the same sign sampling law. -/
theorem binomialSignTailMass_one (m : ℕ) (T : ℝ) :
    binomialSignTailMass 1 m T=
      uniformProbability (fun w : Fin m → Bool => T≤|wordRealSignSum w|) := by
  let E := fun (k : Fin (m+1)) (w : Fin m → Bool) =>
    trueBitCount w=k.val ∧ T≤|(m:ℝ)-2*(k.val:ℝ)|
  have he : (fun w : Fin m → Bool => T≤|wordRealSignSum w|)=
      (fun w => ∃ k : Fin (m+1),E k w) := by
    funext w
    apply propext
    rw [wordRealSignSum_eq_true_count]
    constructor
    · intro h
      exact ⟨⟨trueBitCount w,by have := trueBitCount_le_length w; omega⟩,rfl,h⟩
    · rintro ⟨k,hk,hT⟩
      simpa only [hk] using hT
  rw [he,uniformProbability_exists_unique_eq_sum E (by
    intro w k j hk hj
    apply Fin.ext
    exact hk.1.symm.trans hj.1)]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : T≤|(m:ℝ)-2*(k.val:ℝ)|
  · have heE : E k=(fun w : Fin m → Bool => trueBitCount w=k.val) := by
      funext w
      simp [E,hk]
    rw [heE,uniformProbability_trueBitCount]
    simp [binomialSignTailMass,hk]
  · have heE : E k=(fun _ : Fin m → Bool => False) := by funext w; simp [E,hk]
    rw [heE,uniformProbability_false]
    simp [binomialSignTailMass,hk]

theorem binomialSignTailMass_le_one_power {ell m : ℕ} (hell : 1≤ell) (T : ℝ) :
    binomialSignTailMass ell m T≤binomialSignTailMass 1 m T := by
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : T≤|(m:ℝ)-2*(k.val:ℝ)|
  · simp only [if_pos hk,pow_one]
    have hmass : (m.choose k.val:ℝ)/(2:ℝ)^m≤1 := by
      rw [← uniformProbability_trueBitCount m k.val]
      exact uniformProbability_le_one _
    simpa only [pow_one] using
      pow_le_pow_of_le_one (show 0≤(m.choose k.val:ℝ)/(2:ℝ)^m by positivity) hmass hell
  · simp only [if_neg hk,le_refl]

/-- The discarded part of the actual collision sum after (4.3). -/
theorem binomial_collision_cutoff_tail {ell m : ℕ} (hell : 1≤ell) (hm : 0<m) :
    binomialSignTailMass ell m ((m:ℝ)^(9/16:ℝ))≤
      2*Real.exp (-((m:ℝ)^(1/8:ℝ))/2) := by
  apply (binomialSignTailMass_le_one_power hell _).trans
  rw [binomialSignTailMass_one]
  exact wordRealSignSum_cutoff_tail hm

#print axioms binomial_collision_cutoff_tail
end AiMath.Littlewood
