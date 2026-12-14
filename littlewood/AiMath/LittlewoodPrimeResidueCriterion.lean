module

public import AiMath.LittlewoodFullSignModel
public import OdlyzkoPoonen.Polynomial.ResiduePolynomial
public import OdlyzkoPoonen.Polynomial.DivisorCoefficientUniqueness

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

/-- Coefficient sums in the actual residue classes of a full sign word. -/
noncomputable def residueSignSum {m : ℕ} (k r : ℕ) (w : Fin m → Bool) : ℤ :=
  ∑ i, if i.val%k=r then sign (w i) else 0

noncomputable def fullSignResiduePolynomial {m : ℕ} (k : ℕ) (w : Fin m → Bool) : ℤ[X] :=
  ∑ i, C (sign (w i))*X^(i.val%k)

theorem coeff_fullSignResiduePolynomial {m : ℕ} (k r : ℕ) (w : Fin m → Bool) :
    (fullSignResiduePolynomial k w).coeff r=residueSignSum k r w := by
  simp only [fullSignResiduePolynomial,finsetSum_coeff,coeff_C_mul,coeff_X_pow,residueSignSum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val%k=r
  · simp [hi]
  · simp [hi,Ne.symm hi]

theorem coeff_fullSignResiduePolynomial_above {m k : ℕ} (hk : 0<k)
    (w : Fin m → Bool) (r : ℕ) (hr : k≤r) :
    (fullSignResiduePolynomial k w).coeff r=0 := by
  rw [coeff_fullSignResiduePolynomial,residueSignSum]
  apply Finset.sum_eq_zero
  intro i _
  have hi : i.val%k≠r := by have := Nat.mod_lt i.val hk; omega
  simp only [if_neg hi]

theorem fullSignPolynomial_sub_residue_dvd {m : ℕ} (k : ℕ) (w : Fin m → Bool) :
    (X^k-1 : ℤ[X]) ∣ fullSignPolynomial w-fullSignResiduePolynomial k w := by
  have he : fullSignPolynomial w-fullSignResiduePolynomial k w=
      ∑ i : Fin m,C (sign (w i))*(X^i.val-X^(i.val%k)) := by
    simp only [fullSignPolynomial,ofFn_eq_sum_monomial,fullSignResiduePolynomial,mul_sub,
      Finset.sum_sub_distrib,C_mul_X_pow_eq_monomial]
  rw [he]
  exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right (X_pow_sub_one_dvd_pow_sub_residue k i.val) _)

theorem cyclotomic_dvd_fullSignResidue_iff {m : ℕ} (k : ℕ) (w : Fin m → Bool) :
    cyclotomic k ℤ ∣ fullSignResiduePolynomial k w ↔ cyclotomic k ℤ ∣ fullSignPolynomial w := by
  have hd := dvd_trans (cyclotomic.dvd_X_pow_sub_one k ℤ) (fullSignPolynomial_sub_residue_dvd k w)
  constructor
  · intro h
    simpa only [sub_add_cancel] using dvd_add hd h
  · intro h
    simpa only [sub_sub_cancel] using dvd_sub h hd

theorem coeff_cyclotomic_prime {ell : ℕ} (hp : ell.Prime) (j : ℕ) :
    (cyclotomic ell ℤ).coeff j=if j<ell then 1 else 0 := by
  letI : Fact ell.Prime := ⟨hp⟩
  rw [cyclotomic_prime]
  simp [finsetSum_coeff,coeff_X_pow]

/-- Divisibility by a prime-order cyclotomic polynomial is exactly equality
of all residue sums. No balance, parity, or independence is assumed here. -/
theorem cyclotomic_prime_dvd_fullSign_iff {m ell : ℕ} (hp : ell.Prime) (w : Fin m → Bool) :
    cyclotomic ell ℤ ∣ fullSignPolynomial w ↔
      ∀ r : Fin ell,residueSignSum ell r.val w=residueSignSum ell (ell-1) w := by
  rw [← cyclotomic_dvd_fullSignResidue_iff]
  have hell : 0<ell := hp.pos
  have hlast : ell-1<ell := by omega
  have hdeg : (cyclotomic ell ℤ).natDegree=ell-1 := by rw [natDegree_cyclotomic,Nat.totient_prime hp]
  let c := residueSignSum ell (ell-1) w
  constructor
  · intro hd
    have he : fullSignResiduePolynomial ell w=C c*cyclotomic ell ℤ := by
      apply eq_of_dvd_of_high_coefficients_eq (cyclotomic.monic ell ℤ).ne_zero hd (dvd_mul_left _ _)
      intro i hi
      rw [hdeg] at hi
      rw [coeff_C_mul,coeff_cyclotomic_prime hp]
      by_cases hil : i<ell
      · have heq : i=ell-1 := by omega
        rw [if_pos hil,mul_one,coeff_fullSignResiduePolynomial,heq]
      · rw [if_neg hil,mul_zero,coeff_fullSignResiduePolynomial_above hell w i (by omega)]
    intro r
    have hc := congrArg (fun p : ℤ[X] => p.coeff r.val) he
    rw [coeff_fullSignResiduePolynomial,coeff_C_mul,coeff_cyclotomic_prime hp,if_pos r.isLt,mul_one] at hc
    exact hc
  · intro h
    have he : fullSignResiduePolynomial ell w=C c*cyclotomic ell ℤ := by
      ext i
      rw [coeff_C_mul,coeff_cyclotomic_prime hp]
      by_cases hi : i<ell
      · rw [if_pos hi,mul_one,coeff_fullSignResiduePolynomial]
        exact h ⟨i,hi⟩
      · rw [if_neg hi,mul_zero,coeff_fullSignResiduePolynomial_above hell w i (by omega)]
    rw [he]
    exact dvd_mul_left _ _

#print axioms cyclotomic_prime_dvd_fullSign_iff
end AiMath.Littlewood
