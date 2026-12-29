module

public import Proofs.Witness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A high power has nonnegative coefficients, and its dyadic threshold can be prescribed. -/
@[expose] public section
namespace AMC
open Filter Set Topology Polynomial Finset

variable {L A j k n : ℕ}

theorem negative_bound (hL : 4 ≤ L) (hA : 1 ≤ A) (w : Fin k → Fin 7) :
    0 ≤ (A:ℤ)^min (min n k) (2*L*k-n) + A*term L A n w := by
  by_cases he : orderL L w = n
  · by_cases hi : ∀ i, (w i).val ≠ 3
    · rw [term_eq he hi]; positivity
    push Not at hi
    have le := negative_cost hL he hi
    have h : |(A:ℤ)*term L A n w| = (A:ℤ)^(costWord w + 1) := by
      rw [term,ite_eq_left he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (A:ℤ)),
        Finset.abs_prod,pow_succ',costWord,← Finset.prod_pow_eq_pow_sum]
      simp_rw [factor_norm]
    have hb := h.le.trans (pow_le_pow_right₀ (by omega : 1 ≤ (A:ℤ)) le)
    linarith only [(abs_le.mp hb).1]
  rw [term,ite_eq_right he,mul_zero,add_zero]
  positivity

theorem polyL_positive (hL : 4 ≤ L) (hk : 2*L ≤ k) (hA : 7^k ≤ A) :
    PositiveCoeffs ((polyL L A)^k) := by
  intro n
  by_cases hn : n ≤ 2*L*k
  · obtain ⟨w,he,hi,hw⟩ := word_witness hL hk hn
    let m := min (min n k) (2*L*k-n)
    have h1 : 1 ≤ A := le_trans (Nat.one_le_of_lt (by positivity)) hA
    have e : term L A n w = (A:ℤ)^m := (term_eq he hi).trans (by rw [hw])
    have h := Finset.single_le_sum (f:=fun v : Fin k → Fin 7 =>
      (A:ℤ)^m + A*term L A n v) (fun v _ => negative_bound hL h1 v)
        (Finset.mem_univ w)
    rw [e,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul] at h
    have le := mul_le_mul_of_nonneg_right (show ((7^k:ℕ):ℤ) ≤ A by exact_mod_cast hA)
      (by positivity : 0 ≤ (A:ℤ)^m)
    rw [polyL_coeff]
    exact nonneg_of_mul_nonneg_right
      (by linarith only [h,le,show 0 ≤ (A:ℤ)^m by positivity]) (by omega : 0 < (A:ℤ))
  rw [coeff_eq_zero_of_natDegree_lt (by
    rw [natDegree_pow,(polyL_monic hL A).2,mul_comm];omega)]

theorem positive_threshold (J : ℕ) :
    ∃ p : ℤ[X], p.Monic ∧ 0 < p.natDegree ∧
      (∀ j ≤ J, ¬ PositiveCoeffs (p^(2^j))) ∧ PositiveCoeffs (p^(2^(J+1))) := by
  classical
  let L := 2*2^J+4
  have hL : 4 ≤ L := by unfold L; omega
  let k := 2^(2*L)
  have hk : 2*L ≤ k := (Nat.lt_two_pow_self).le
  let A := 7^k
  let p := polyL L A
  have hp := polyL_monic hL A
  have ex : ∃ v : ℕ, PositiveCoeffs (p^(2^v)) := ⟨2*L,polyL_positive hL hk le_rfl⟩
  let v := Nat.find ex
  have hv : J < v := by
    by_contra! hle
    have le := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hle
    exact negative_middle hL (by positivity : 0 < 2^v) (by unfold L; omega) A (Nat.find_spec ex)
  refine ⟨p^(2^(v-(J+1))),hp.1.pow _,?_,?_,?_⟩
  · rw [natDegree_pow]
    unfold p
    rw [hp.2]
    positivity
  · intro j hj
    rw [← pow_mul,← pow_add]
    exact Nat.find_min ex (show v-(J+1)+j < v by omega)
  rw [← pow_mul,← pow_add,Nat.sub_add_cancel hv]
  exact Nat.find_spec ex

end AMC
