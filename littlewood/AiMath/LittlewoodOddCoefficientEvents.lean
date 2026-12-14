module

public import AiMath.LittlewoodLowCyclotomicOrders
public import AiMath.LittlewoodCyclotomicFourCancellation

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- A sum of an odd number of signs cannot vanish. -/
theorem fullSign_eval_one_ne_zero_of_odd {m : ℕ} (hm : Odd m) (w : Fin m → Bool) :
    (fullSignPolynomial w).eval 1≠0 := by
  rw [fullSignPolynomial_eval_one]
  obtain ⟨r,hr⟩ := hm
  omega

/-- The three events excluded on odd coefficient counts are impossible
sample by sample, rather than only having a zero asymptotic main term. -/
theorem fullSign_no_one_two_four_of_odd {m : ℕ} (hm : Odd m) (w : Fin m → Bool) :
    ¬cyclotomic 1 ℤ ∣ fullSignPolynomial w ∧ ¬cyclotomic 2 ℤ ∣ fullSignPolynomial w ∧
      ¬cyclotomic 4 ℤ ∣ fullSignPolynomial w := by
  refine ⟨?_,?_,?_⟩
  · rw [cyclotomic_one_dvd_iff_eval_one]
    exact fullSign_eval_one_ne_zero_of_odd hm w
  · rw [cyclotomic_two_dvd_iff_minus_one,fullSignPolynomial_eval_minus_one]
    exact fullSign_eval_one_ne_zero_of_odd hm _
  · intro h4
    let v := quarterTurnSignWord w
    have hv : quarterTurnSignWord v=w := quarterTurnSignWord_involutive m w
    have hpar := (cyclotomic_four_quarter_iff v).mp (by rwa [hv])
    apply fullSign_eval_one_ne_zero_of_odd hm v
    rw [fullSignPolynomial_eval_one_parity,hpar.1,hpar.2,add_zero]

theorem sign_no_one_two_four_of_odd {n : ℕ} (hn : Odd (n+1)) (w : Fin n → Bool) :
    ¬cyclotomic 1 ℤ ∣ signPolynomial w ∧ ¬cyclotomic 2 ℤ ∣ signPolynomial w ∧
      ¬cyclotomic 4 ℤ ∣ signPolynomial w := by
  let u : Fin (n+1) → Bool := Fin.snoc w false
  have hu : fullSignPolynomial u=signPolynomial w := by
    simpa [u,sign] using fullSignPolynomial_normalized false w
  simpa only [hu] using fullSign_no_one_two_four_of_odd hn u

theorem low_four_odd_iff {n : ℕ} (hn : Odd (n+1)) (w : Fin n → Bool) :
    HasLowDegreeCyclotomicDivisor 4 (signPolynomial w) ↔
      cyclotomic 3 ℤ ∣ signPolynomial w ∨ cyclotomic 6 ℤ ∣ signPolynomial w := by
  obtain ⟨h1,h2,h4⟩ := sign_no_one_two_four_of_odd hn w
  rw [low_cyclotomic_four_iff]
  simp only [h1,h2,h4,false_or]

/-- Exact two-event inclusion-exclusion under finite uniform probability. -/
theorem uniformProbability_or_eq_add_sub {α : Type*} [Fintype α] (A B : α → Prop) :
    uniformProbability (fun w => A w ∨ B w)=uniformProbability A+uniformProbability B-
      uniformProbability (fun w => A w ∧ B w) := by
  simp_rw [uniformProbability_eq_average_indicator]
  unfold uniformAverage
  rw [← add_div,← sub_div]
  congr 1
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases ha : A w <;> by_cases hb : B w <;> simp [ha,hb]

/-- On the odd coefficient subsequence, only the intersection of the two
quadratic events survives in the finite union error. -/
theorem low_four_odd_probability_eq {n : ℕ} (hn : Odd (n+1)) :
    signProbability n (HasLowDegreeCyclotomicDivisor 4)=
      signProbability n (fun p => cyclotomic 3 ℤ ∣ p)+signProbability n (fun p => cyclotomic 6 ℤ ∣ p)-
      signProbability n (fun p => cyclotomic 3 ℤ ∣ p ∧ cyclotomic 6 ℤ ∣ p) := by
  have he : (fun w : Fin n → Bool => HasLowDegreeCyclotomicDivisor 4 (signPolynomial w))=
      (fun w => cyclotomic 3 ℤ ∣ signPolynomial w ∨ cyclotomic 6 ℤ ∣ signPolynomial w) := by
    funext w
    exact propext (low_four_odd_iff hn w)
  unfold signProbability
  rw [he,uniformProbability_or_eq_add_sub]

#print axioms low_four_odd_probability_eq
end AiMath.Littlewood
