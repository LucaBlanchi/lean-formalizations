module

public import AiMath.LittlewoodFullSignModel
public import OdlyzkoPoonen.Probability.BernoulliCount
public import OdlyzkoPoonen.Polynomial.CyclotomicDivisors
public import OdlyzkoPoonen.Asymptotics.CentralBinomial

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

/-- Exact mass that a sum of m independent fair signs is zero. -/
noncomputable def balancedSignMass (m : ℕ) : ℝ :=
  if Even m then (m.choose (m/2):ℝ)/(2:ℝ)^m else 0

theorem fullSignPolynomial_eval_one {m : ℕ} (w : Fin m → Bool) :
    (fullSignPolynomial w).eval 1=(m:ℤ)-2*(trueBitCount w:ℤ) := by
  simp only [fullSignPolynomial,ofFn_eq_sum_monomial,eval_finsetSum,eval_monomial,one_pow,mul_one]
  simp_rw [sign_bitValue]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    ← Finset.mul_sum,sum_bitValue_eq_trueBitCount]

theorem uniformProbability_sign_sum_zero (m : ℕ) :
    uniformProbability (fun w : Fin m → Bool => (fullSignPolynomial w).eval 1=0)=balancedSignMass m := by
  by_cases hm : Even m
  · obtain ⟨r,hr⟩ := hm
    have he : m=2*r := by omega
    have hevent : (fun w : Fin m → Bool => (fullSignPolynomial w).eval 1=0)=
        (fun w : Fin m → Bool => trueBitCount w=m/2) := by
      funext w
      apply propext
      rw [fullSignPolynomial_eval_one]
      have hcast : (m:ℤ)=2*(r:ℤ) := by exact_mod_cast he
      have hdiv : m/2=r := by omega
      rw [hdiv]
      omega
    rw [hevent,uniformProbability_trueBitCount,balancedSignMass,if_pos (show Even m from ⟨r,hr⟩)]
  · have hevent : (fun w : Fin m → Bool => (fullSignPolynomial w).eval 1=0)=(fun _ => False) := by
      funext w
      apply propext
      constructor
      · intro hz
        rw [fullSignPolynomial_eval_one] at hz
        apply hm
        exact ⟨trueBitCount w,by omega⟩
      · exact False.elim
    rw [hevent,uniformProbability_false,balancedSignMass,if_neg hm]

/-- Complement the signs at odd powers; this preserves the uniform law. -/
def alternatingSignWord {m : ℕ} (w : Fin m → Bool) (i : Fin m) : Bool :=
  if i.val%2=1 then !w i else w i

theorem alternatingSignWord_involutive (m : ℕ) : Function.Involutive (@alternatingSignWord m) := by
  intro w
  funext i
  dsimp only [alternatingSignWord]
  split_ifs <;> simp

theorem signed_sign (j : ℕ) (b : Bool) :
    sign b*(-1:ℤ)^j=sign (if j%2=1 then !b else b) := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · cases b <;> simp [hj,sign]
  · cases b <;> simp [hj,sign]

theorem fullSignPolynomial_eval_minus_one {m : ℕ} (w : Fin m → Bool) :
    (fullSignPolynomial w).eval (-1)=(fullSignPolynomial (alternatingSignWord w)).eval 1 := by
  simp only [fullSignPolynomial,ofFn_eq_sum_monomial,eval_finsetSum,eval_monomial,one_pow,mul_one]
  apply Finset.sum_congr rfl
  intro i _
  exact signed_sign i.val (w i)

theorem cyclotomic_one_dvd_iff_eval_one (P : ℤ[X]) : cyclotomic 1 ℤ ∣ P ↔ P.eval 1=0 := by
  simpa only [cyclotomic_one,IsRoot.def,C_1] using (dvd_iff_isRoot (p:=P) (a:=(1:ℤ)))

/-- The two linear factors have exactly the same probability, with the
necessary parity restriction on the number of coefficients retained. -/
theorem signProbability_cyclotomic_one (N : ℕ) :
    signProbability N (fun p => cyclotomic 1 ℤ ∣ p)=balancedSignMass (N+1) := by
  rw [← uniformProbability_fullSign_divisor]
  simp_rw [cyclotomic_one_dvd_iff_eval_one]
  exact uniformProbability_sign_sum_zero (N+1)

theorem signProbability_cyclotomic_two (N : ℕ) :
    signProbability N (fun p => cyclotomic 2 ℤ ∣ p)=balancedSignMass (N+1) := by
  rw [← uniformProbability_fullSign_divisor]
  simp_rw [cyclotomic_two_dvd_iff_minus_one,fullSignPolynomial_eval_minus_one]
  rw [uniformProbability_bijective (alternatingSignWord_involutive (N+1)).bijective
    (fun w : Fin (N+1) → Bool => (fullSignPolynomial w).eval 1=0)]
  exact uniformProbability_sign_sum_zero (N+1)

theorem balancedSignMass_two_mul (r : ℕ) : balancedSignMass (2*r)=centralBinomialMass r := by
  rw [balancedSignMass,if_pos (even_two_mul r),centralBinomialMass_eq_choose]
  simp

/-- Quantitative version of (4.2), with explicit error and no asymptotic
hypothesis. Here 2r is the number of coefficients. -/
theorem signProbability_linear_factor_error {r : ℕ} (hr : 1≤r) :
    |signProbability (2*r-1) (fun p => cyclotomic 1 ℤ ∣ p)-1/Real.sqrt (Real.pi*r)|≤
      (1/Real.sqrt (Real.pi*r))/(2*(r:ℝ)+1) := by
  have he : 2*r-1+1=2*r := by omega
  rw [signProbability_cyclotomic_one,he,balancedSignMass_two_mul]
  exact centralBinomialMass_abs_sub_sqrt_le hr

#print axioms signProbability_cyclotomic_one
#print axioms signProbability_cyclotomic_two
#print axioms signProbability_linear_factor_error
end AiMath.Littlewood
