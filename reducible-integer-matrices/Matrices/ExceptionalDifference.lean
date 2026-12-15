module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Matrices

open MvPolynomial Finset

variable {ι K : Type*} [Fintype ι] [Field K]

private lemma monomial_difference (d : ι →₀ ℕ) (c : K) (y : ι → K) :
    ∃ M : ι → MvPolynomial ι K, (∀ i, (M i).totalDegree ≤ d.degree) ∧
      monomial d c - C (eval y (monomial d c)) = ∑ i, M i * (X i - C (y i)) := by
  classical
  induction d using Finsupp.induction with
  | zero => exact ⟨0, by simp, by simp [← C_apply]⟩
  | single_add a n d ha hn ih =>
    clear ha hn
    induction n with
    | zero => simpa using ih
    | succ n ih' =>
      obtain ⟨M,hd,he⟩ := ih'
      let e := Finsupp.single a n + d
      have hh : Finsupp.single a (n+1) + d = Finsupp.single a 1 + e := by
        unfold e
        rw [add_comm n, Finsupp.single_add, add_assoc]
      rw [hh, monomial_single_add, pow_one]
      refine ⟨fun i => (if i = a then monomial e c else 0) + C (y a) * M i, ?_, ?_⟩
      · intro i
        rw [map_add, Finsupp.degree_single]
        refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · split
          · exact (totalDegree_monomial_le _ _).trans (Nat.le_add_left _ _)
          · simp
        · apply (totalDegree_mul _ _).trans
          rw [totalDegree_C, zero_add]
          exact (hd i).trans (Nat.le_add_left _ _)
      · simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq',
          mem_univ, ite_true, mul_assoc, ← mul_sum]
        rw [← he, map_mul, eval_X, map_mul]
        unfold e
        ring

/-- Divided differences of bounded degree with the correct diagonal Jacobian. -/
theorem exceptional_difference (f : MvPolynomial ι K) (y : ι → K) :
    ∃ M : ι → MvPolynomial ι K, (∀ i, (M i).totalDegree ≤ f.totalDegree) ∧
      f - C (eval y f) = ∑ i, M i * (X i - C (y i)) ∧
      ∀ i, eval y (M i) = eval y (pderiv i f) := by
  classical
  choose M hd he using fun d => monomial_difference d (f.coeff d) y
  let G (i : ι) := ∑ d ∈ f.support, M d i
  have hg : f - C (eval y f) = ∑ i, G i * (X i - C (y i)) := by
    conv_lhs => rw [f.as_sum]
    simp only [G, map_sum, ← sum_sub_distrib, he, sum_mul]
    rw [sum_comm]
  refine ⟨G, fun i => totalDegree_finsetSum_le fun d h => (hd d i).trans (le_totalDegree h),
    hg, fun i => ?_⟩
  have ht := congrArg (fun p => eval y (pderiv i p)) hg
  simp only [map_sub, pderiv_C, sub_zero, map_sum, Derivation.leibniz,
    smul_eq_mul, map_add, map_mul, eval_X, eval_C, sub_self, zero_mul, add_zero] at ht
  rw [ht, sum_eq_single_of_mem i (mem_univ _) (by
    intro j _ hj
    simp [pderiv_X_of_ne hj])]
  simp
end Matrices
