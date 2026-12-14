module

public import AiMath.LittlewoodFinite
public import AiMath.LittlewoodDivisor
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical
noncomputable def signPolynomial {n : ℕ} (w : Fin n → Bool) : ℤ[X] :=
  ofFn n (fun i => sign (w i)) + X^n

theorem sign_injective : Function.Injective sign := by decide

theorem signPolynomial_coeff_low {n : ℕ} (w : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (signPolynomial w).coeff i = sign (w ⟨i,hi⟩) := by
  simp [signPolynomial, ofFn_coeff_eq_val_of_lt _ hi, coeff_X_pow, ne_of_lt hi]

theorem signPolynomial_coeff_high {n : ℕ} (w : Fin n → Bool) (i : ℕ) (hi : n ≤ i) :
    (signPolynomial w).coeff i = if i = n then 1 else 0 := by
  simp [signPolynomial, ofFn_coeff_eq_zero_of_ge _ hi, coeff_X_pow, eq_comm]

theorem signPolynomial_injective (n : ℕ) : Function.Injective (@signPolynomial n) := by
  intro u v h
  funext i
  apply sign_injective
  have hc := congrArg (fun p : ℤ[X] => p.coeff i.val) h
  simpa only [signPolynomial_coeff_low _ _ i.isLt] using hc

/-- The coefficient description of the monic Littlewood family. -/
def HasSignCoefficients (n : ℕ) (p : ℤ[X]) : Prop :=
    p.coeff n = 1 ∧ (∀ i < n, p.coeff i = 1 ∨ p.coeff i = -1) ∧
      ∀ i, n < i → p.coeff i = 0

theorem signPolynomial_spec {n : ℕ} (w : Fin n → Bool) :
    HasSignCoefficients n (signPolynomial w) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [signPolynomial_coeff_high _ n (le_refl n)]
  · intro i hi
    rw [signPolynomial_coeff_low _ _ hi]
    cases w ⟨i,hi⟩ <;> simp [sign]
  · intro i hi
    rw [signPolynomial_coeff_high _ _ hi.le]
    simp [ne_of_gt hi]

theorem signPolynomial_complete {n : ℕ} {p : ℤ[X]}
    (hp : HasSignCoefficients n p) : ∃ w : Fin n → Bool, signPolynomial w=p := by
  let w : Fin n → Bool := fun i => decide (p.coeff i.val = -1)
  refine ⟨w, ?_⟩
  ext i
  by_cases hi : i<n
  · rw [signPolynomial_coeff_low _ _ hi]
    rcases hp.2.1 i hi with hc | hc
    · simp [w, hc, sign]
    · simp [w, hc, sign]
  · rw [signPolynomial_coeff_high _ _ (by omega)]
    by_cases hn : i=n
    · subst i
      simp [hp.1]
    · rw [ite_eq_right hn, hp.2.2 i (by omega)]

#print axioms signPolynomial_spec
#print axioms signPolynomial_complete

/-- The counting version of (2.1). Exactly n coefficients are independent;
the leading coefficient is fixed to one. -/
theorem fixed_divisor_count (n : ℕ) (J : ℤ[X]) (h : J.natDegree ≤ n) :
    Fintype.card {w : Fin n → Bool // J ∣ signPolynomial w} ≤ 2^(n-J.natDegree) := by
  classical
  let tail : {w : Fin n → Bool // J ∣ signPolynomial w} →
      (Fin (n-J.natDegree) → Bool) := fun w i => w.val ⟨J.natDegree+i.val, by omega⟩
  have hinj : Function.Injective tail := by
    intro u v huv
    apply Subtype.ext
    apply signPolynomial_injective n
    apply fixed_divisor_tail_injective J _ _ u.property v.property
    intro i hi
    by_cases hin : i < n
    · have hp : i-J.natDegree < n-J.natDegree := by omega
      have hh := congrFun huv ⟨i-J.natDegree,hp⟩
      simp only [tail, Nat.add_sub_of_le hi] at hh
      simp only [signPolynomial_coeff_low _ _ hin]
      exact congrArg sign hh
    · rw [signPolynomial_coeff_high _ _ (by omega), signPolynomial_coeff_high _ _ (by omega)]
  have hc := Fintype.card_le_of_injective tail hinj
  simpa using hc

/-- Formula (2.1) in the exact uniform sign model. -/
theorem fixed_divisor_probability (n : ℕ) (J : ℤ[X]) (h : J.natDegree ≤ n) :
    (Fintype.card {w : Fin n → Bool // J ∣ signPolynomial w} : ℚ) / 2^n ≤
      1 / 2^J.natDegree := by
  have hc : (Fintype.card {w : Fin n → Bool // J ∣ signPolynomial w} : ℚ) ≤
      (2 : ℚ)^(n-J.natDegree) := by exact_mod_cast fixed_divisor_count n J h
  have he : (2 : ℚ)^(n-J.natDegree) * 2^J.natDegree = 2^n := by
    rw [← pow_add, Nat.sub_add_cancel h]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (2 : ℚ)^(n-J.natDegree) * 2^J.natDegree :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by simpa using he
#print axioms fixed_divisor_probability
#print axioms signPolynomial_injective
#print axioms fixed_divisor_count
end AiMath.Littlewood
