module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Matrices
open Finset
noncomputable section

/-- §8. An index k contributes to the last k−1 nonconstant coefficients. -/
def ramificationModulus (m : ℕ) (q : ℕ → ℝ) (j : ℕ) :=
  ∏ k ∈ Icc 2 m, if m+2 ≤ j+k then q k else 1

theorem ramification_weight {m k : ℕ} (hk : k ∈ Icc 2 m) :
    k*m ≤ ∑ j ∈ Icc 2 m, if m+2 ≤ j+k then 2*j else 0 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  let L := m+2-k
  have he : (Icc 2 m).filter (fun j => m+2 ≤ j+k) = Icc L m := by
    ext j
    simp only [mem_filter,mem_Icc]
    unfold L
    omega
  rw [← sum_filter,he,← mul_sum,two_mul]
  have hw : (∑ j ∈ Icc L m, j) = ∑ j ∈ Icc L m, (L+m-j) := by
    refine sum_bij (fun j _ => L+m-j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_Icc] at hj ⊢
      omega
    · intro i hi j hj h
      rw [mem_Icc] at hi hj
      omega
    · intro j hj
      rw [mem_Icc] at hj
      exact ⟨L+m-j,mem_Icc.mpr (by omega),by omega⟩
    · intro j hj
      rw [mem_Icc] at hj
      omega
  conv_rhs => rhs; rw [hw]
  rw [← sum_add_distrib]
  have hh : ∑ j ∈ Icc L m, (j+(L+m-j)) = ∑ _j ∈ Icc L m, (L+m) :=
    sum_congr rfl fun j hj => by have h := mem_Icc.mp hj;omega
  rw [hh,sum_const,smul_eq_mul,Nat.card_Icc]
  have he' : m+1-L = k-1 := by unfold L; omega
  rw [he']
  have hL : L+k = m+2 := by unfold L;omega
  have h1 : k-1+1=k := by omega
  have h2 : k-2+2=k := by omega
  have h3 : m+1-k+k=m+1 := by omega
  nlinarith [congrArg (fun x => (k-1)*x) hL,congrArg (fun x => x*k) h1,
    congrArg (fun x => x*m) h1,congrArg (fun x => x*(m+1-k)) h2,congrArg (fun x => k*x) h3]

theorem ramification_savings {m : ℕ} (hm : 0 < m) {T : ℝ} (ht : 1 ≤ T)
    (q : ℕ → ℝ) (hq : ∀ k ∈ Icc 2 m, 1 ≤ q k) (hc : ∏ k ∈ Icc 2 m,q k ≤ T^m) :
    (∏ k ∈ Icc 2 m, q k^k) ≤ (∏ j ∈ Icc 2 m, min (T^j) (ramificationModulus m q j))^2 := by
  have ht0 := zero_le_one.trans ht
  have hn j : 1 ≤ ramificationModulus m q j := by
    apply one_le_prod₀
    intro k hk
    split
    · exact hq _ hk
    · exact le_rfl
  have hm' j : ramificationModulus m q j ≤ T^m := by
    refine le_trans (b := ∏ k ∈ Icc 2 m,q k) ?_ hc
    apply prod_le_prod₀
    · intro k hk
      split
      · exact zero_le_one.trans (hq k hk)
      · exact zero_le_one
    · intro k hk
      split
      · exact le_rfl
      · exact hq _ hk
  have hstep j (hj : j ∈ Icc 2 m) : ramificationModulus m q j ^ j ≤
      min (T^j) (ramificationModulus m q j)^m := by
    rcases le_total (T^j) (ramificationModulus m q j) with h|h
    · rw [min_eq_left h,← pow_mul,Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (zero_le_one.trans (hn j)) (hm' j) _
    · rw [min_eq_right h]
      exact pow_le_pow_right₀ (hn _) (mem_Icc.mp hj).2
  apply le_of_pow_le_pow_left₀ hm.ne' (sq_nonneg _)
  rw [← pow_mul,Nat.mul_comm 2 m,pow_mul,← prod_pow,← prod_pow]
  refine le_trans (b := (∏ j ∈ Icc 2 m, ramificationModulus m q j ^ j)^2) ?_
    (pow_le_pow_left₀ (prod_nonneg fun j _ => pow_nonneg (zero_le_one.trans (hn j)) _)
      (prod_le_prod₀ (fun j _ => pow_nonneg (zero_le_one.trans (hn j)) _) hstep) _)
  simp only [ramificationModulus,← prod_pow,← pow_mul]
  rw [prod_comm (s := Icc 2 m) (t := Icc 2 m)]
  apply prod_le_prod₀ (fun k hk => pow_nonneg (zero_le_one.trans (hq k hk)) _)
  intro k hk
  refine (pow_le_pow_right₀ (hq k hk) (ramification_weight hk)).trans_eq ?_
  rw [← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro j hj
  by_cases hj' : m+2 ≤ j+k
  · rw [ite_eq_left hj',ite_eq_left hj',Nat.mul_comm]
  · rw [ite_eq_right hj',ite_eq_right hj',pow_zero,one_pow]

theorem imprimitive_cost {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (h : 5 ≤ d*m) :
    m*(d*(d+1)/2)+d*(m*(m-1)/2) ≤ (d*m)*(d*m-1)/2 := by
  have hh : d+m+1 ≤ d*m := by
    by_cases h' : d = 2
    · subst d;omega
    · nlinarith
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  calc
    _ ≤ m*(d*(d+1))+d*(m*(m-1)) := by
      rw [add_mul,mul_assoc,mul_assoc d]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
        (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
    _ = d*m*(d+m) := by
      obtain _|m := m
      · omega
      rw [Nat.add_sub_cancel]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem degenerate_savings {n : ℕ} (hn : 5 ≤ n) :
    n ≤ 2*n-4 ∧ n ≤ 3*n-9 ∧ n ≤ 2*n-5 := by omega

end
end Matrices
