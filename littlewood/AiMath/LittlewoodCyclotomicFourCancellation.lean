module

public import AiMath.LittlewoodLinearFactors
public import OdlyzkoPoonen.Polynomial.SmallCyclotomicRemainders

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

/-- The sums over the even and odd exponents of a full sign word. -/
noncomputable def paritySignSum {m : ℕ} (w : Fin m → Bool) (r : ℕ) : ℤ :=
  ∑ i, if i.val%2=r then sign (w i) else 0

def quarterTurnSignWord {m : ℕ} (w : Fin m → Bool) (i : Fin m) : Bool :=
  if (i.val/2)%2=1 then !w i else w i

theorem quarterTurnSignWord_involutive (m : ℕ) : Function.Involutive (@quarterTurnSignWord m) := by
  intro w
  funext i
  dsimp only [quarterTurnSignWord]
  split_ifs <;> simp

theorem fullSignPolynomial_eval_one_parity {m : ℕ} (w : Fin m → Bool) :
    (fullSignPolynomial w).eval 1=paritySignSum w 0+paritySignSum w 1 := by
  simp only [fullSignPolynomial,ofFn_eq_sum_monomial,eval_finsetSum,eval_monomial,one_pow,mul_one,
    paritySignSum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi <;> simp [hi]

theorem fullSignPolynomial_eval_minus_one_parity {m : ℕ} (w : Fin m → Bool) :
    (fullSignPolynomial w).eval (-1)=paritySignSum w 0-paritySignSum w 1 := by
  simp only [fullSignPolynomial,ofFn_eq_sum_monomial,eval_finsetSum,eval_monomial,
    paritySignSum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi <;> simp [hi]

/-- Changing the sign of the coefficient at exponents 2,3 modulo four
converts reduction at i into ordinary even/odd coefficient sums. -/
theorem quarter_monomial_remainder (j : ℕ) (b : Bool) :
    (monomial j (sign (if (j/2)%2=1 then !b else b)) : ℤ[X]) %ₘ cyclotomic 4 ℤ=
      monomial (j%2) (sign b) := by
  have hd := dvd_trans (cyclotomic.dvd_X_pow_sub_one 4 ℤ)
    (X_pow_sub_one_dvd_pow_sub_residue 4 j)
  have he := modByMonic_eq_of_dvd_sub (cyclotomic.monic 4 ℤ) hd
  have htab := cyclotomic_four_power_remainders ⟨j%4,Nat.mod_lt _ (by omega)⟩
  have hmod := he.trans htab
  rw [← C_mul_X_pow_eq_monomial,C_mul',smul_modByMonic,hmod]
  have hhalf : (j/2)%2=(j%4)/2 := by omega
  have hpar : j%2=(j%4)%2 := by omega
  have hj : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  rcases hj with hj | hj | hj | hj
  all_goals cases b <;> simp [hhalf,hpar,hj,sign,smul_eq_C_mul,← C_mul_X_pow_eq_monomial]

theorem fullSignPolynomial_quarter_remainder {m : ℕ} (w : Fin m → Bool) :
    fullSignPolynomial (quarterTurnSignWord w) %ₘ cyclotomic 4 ℤ=
      monomial 0 (paritySignSum w 0)+monomial 1 (paritySignSum w 1) := by
  change modByMonicHom (cyclotomic 4 ℤ) (fullSignPolynomial (quarterTurnSignWord w))=_
  rw [fullSignPolynomial,ofFn_eq_sum_monomial,map_sum]
  change (∑ i : Fin m, (monomial i.val (sign (quarterTurnSignWord w i)) : ℤ[X]) %ₘ cyclotomic 4 ℤ)=_
  simp_rw [quarterTurnSignWord,quarter_monomial_remainder]
  simp only [paritySignSum,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi <;> simp [hi]

theorem cyclotomic_four_quarter_iff {m : ℕ} (w : Fin m → Bool) :
    cyclotomic 4 ℤ ∣ fullSignPolynomial (quarterTurnSignWord w) ↔
      paritySignSum w 0=0 ∧ paritySignSum w 1=0 := by
  rw [← modByMonic_eq_zero_iff_dvd (cyclotomic.monic 4 ℤ),fullSignPolynomial_quarter_remainder]
  constructor
  · intro he
    have h0 := congrArg (fun p : ℤ[X] => p.coeff 0) he
    have h1 := congrArg (fun p : ℤ[X] => p.coeff 1) he
    norm_num only [coeff_add,coeff_monomial,coeff_zero,ite_true,ite_false,add_zero,zero_add] at h0 h1
    exact ⟨h0,h1⟩
  · rintro ⟨h0,h1⟩
    simp [h0,h1]

theorem linear_factors_full_iff {m : ℕ} (w : Fin m → Bool) :
    (cyclotomic 1 ℤ ∣ fullSignPolynomial w ∧ cyclotomic 2 ℤ ∣ fullSignPolynomial w) ↔
      paritySignSum w 0=0 ∧ paritySignSum w 1=0 := by
  rw [cyclotomic_one_dvd_iff_eval_one,cyclotomic_two_dvd_iff_minus_one,
    fullSignPolynomial_eval_one_parity,fullSignPolynomial_eval_minus_one_parity]
  constructor
  · rintro ⟨h0,h1⟩
    constructor <;> omega
  · rintro ⟨h0,h1⟩
    simp [h0,h1]

/-- Exact cancellation used in §4, valid in every degree, including the
cases where the necessary divisibility by four fails. -/
theorem signProbability_cyclotomic_four_eq_linear_intersection (N : ℕ) :
    signProbability N (fun p => cyclotomic 4 ℤ ∣ p)=
      signProbability N (fun p => cyclotomic 1 ℤ ∣ p ∧ cyclotomic 2 ℤ ∣ p) := by
  rw [← uniformProbability_fullSign_divisor]
  rw [← uniformProbability_fullSign_eq N (fun p => cyclotomic 1 ℤ ∣ p ∧ cyclotomic 2 ℤ ∣ p)
    (fun s P => by simp only [sign_scalar_divisibility])]
  calc
    _ = uniformProbability (fun w : Fin (N+1) → Bool =>
        cyclotomic 4 ℤ ∣ fullSignPolynomial (quarterTurnSignWord w)) :=
      (uniformProbability_bijective (quarterTurnSignWord_involutive (N+1)).bijective
        (fun w : Fin (N+1) → Bool => cyclotomic 4 ℤ ∣ fullSignPolynomial w)).symm
    _ = _ := by simp_rw [cyclotomic_four_quarter_iff,linear_factors_full_iff]

#print axioms signProbability_cyclotomic_four_eq_linear_intersection
end AiMath.Littlewood
