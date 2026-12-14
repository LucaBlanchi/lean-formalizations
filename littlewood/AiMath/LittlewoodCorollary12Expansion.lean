module

public import AiMath.LittlewoodSmallIntersectionBounds
public import AiMath.LittlewoodFiveEventBound
public import AiMath.LittlewoodLowCyclotomicOrders
public import AiMath.LittlewoodSmallCyclotomicAsymptotics
public import AiMath.LittlewoodCyclotomicFourCancellation
public import AiMath.LittlewoodLinearAsymptotics
public import AiMath.LittlewoodCorollary12Targets

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter Asymptotics
open scoped Classical

noncomputable def smallPrincipalProbability (n : ℕ) : ℝ :=
  signProbability n (fun p => cyclotomic 1 ℤ ∣ p)+signProbability n (fun p => cyclotomic 2 ℤ ∣ p)+
  signProbability n (fun p => cyclotomic 3 ℤ ∣ p)+signProbability n (fun p => cyclotomic 6 ℤ ∣ p)

/-- The order-four event cancels the sole degree-two pair. Bonferroni
leaves only the nine explicitly bounded intersections. -/
theorem low_four_probability_error_bound (n : ℕ) :
    |signProbability n (HasLowDegreeCyclotomicDivisor 4)-smallPrincipalProbability n|≤
      smallCyclotomicPairError n := by
  have h := five_event_cancellation_bound
    (fun w : Fin n → Bool => cyclotomic 1 ℤ ∣ signPolynomial w)
    (fun w => cyclotomic 2 ℤ ∣ signPolynomial w)
    (fun w => cyclotomic 4 ℤ ∣ signPolynomial w)
    (fun w => cyclotomic 3 ℤ ∣ signPolynomial w)
    (fun w => cyclotomic 6 ℤ ∣ signPolynomial w)
    (signProbability_cyclotomic_four_eq_linear_intersection n)
  have he : (fun w : Fin n → Bool => cyclotomic 1 ℤ ∣ signPolynomial w ∨
      cyclotomic 2 ℤ ∣ signPolynomial w ∨ cyclotomic 4 ℤ ∣ signPolynomial w ∨
      cyclotomic 3 ℤ ∣ signPolynomial w ∨ cyclotomic 6 ℤ ∣ signPolynomial w)=
      (fun w => HasLowDegreeCyclotomicDivisor 4 (signPolynomial w)) := by
    funext w
    apply propext
    rw [low_cyclotomic_four_iff]
    tauto
  rw [he] at h
  exact h

theorem low_four_probability_isBigO :
    (fun n : ℕ => signProbability n (HasLowDegreeCyclotomicDivisor 4)-smallPrincipalProbability n)=O[atTop]
      (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(3:ℝ)/2)) := by
  apply (IsBigO.of_norm_eventuallyLE (Filter.Eventually.of_forall (fun n => ?_))).trans
    smallCyclotomicPairError_isBigO
  simpa only [Real.norm_eq_abs] using low_four_probability_error_bound n

theorem small_principal_asymptotic :
    (fun n : ℕ => smallPrincipalProbability n-corollary12MainTerm n)=O[atTop]
      (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(3:ℝ)/2)) := by
  have hscale := nat_add_one_rpow_isBigO (by norm_num : -(2:ℝ)≤-(3:ℝ)/2)
  have h3 := signProbability_cyclotomic_three_asymptotic.trans hscale
  have h6 := signProbability_cyclotomic_six_asymptotic.trans hscale
  have h := ((signProbability_cyclotomic_one_asymptotic.add
    signProbability_cyclotomic_two_asymptotic).add h3).add h6
  convert! h using 1
  funext n
  dsimp only [smallPrincipalProbability,corollary12MainTerm]
  split_ifs <;> ring

/-- The full-sequence two-term expansion in Corollary 1.2, with both
arithmetic indicators and the stated O((n+1)^(-3/2)) remainder. -/
theorem corollary_12_expansion : Corollary12Expansion := by
  have hr := signProbability_reducible_finite_cyclotomic_approximation 4 (by omega)
  norm_num only [Nat.cast_ofNat,show -(4:ℝ)/2= -(2:ℝ) by norm_num] at hr
  have hr' := (hr.trans (nat_rpow_isBigO_add_one (-(2:ℝ)))).trans
    (nat_add_one_rpow_isBigO (by norm_num : -(2:ℝ)≤-(3:ℝ)/2))
  have h := (hr'.add low_four_probability_isBigO).add small_principal_asymptotic
  unfold Corollary12Expansion
  convert! h using 1
  funext n
  ring

#print axioms corollary_12_expansion
end AiMath.Littlewood
