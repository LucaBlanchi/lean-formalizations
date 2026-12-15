module

public import Matrices.GraphStep
public import Mathlib.Order.Fin.Basic

@[expose] public section


namespace Matrices
open Module
noncomputable section

abbrev RatSpace (n : ℕ) := Submodule ℚ (Fin n → ℚ)

variable {n r : ℕ}

def flagSteps (m : Fin (r+1) → ℕ) (W : RatSpace n) (F : Fin r → RatSpace n) : Prop :=
  ∀ i : Fin r, (Fin.cons W F : Fin (r+1) → RatSpace n) i.castSucc ≤ F i ∧
    finrank ℚ (F i) = finrank ℚ ((Fin.cons W F : Fin (r+1) → RatSpace n) i.castSucc) + m i.castSucc

def chainHeight (m : Fin (r+1) → ℕ) (F : Fin r → RatSpace n) : ℝ :=
  ∏ i : Fin r, rationalHeight (F i) ^ (m i.castSucc + m i.succ)

def chainTailSum (m : Fin (r+1) → ℕ) := ∑ i : Fin r, m i.succ

def chainTail (m : Fin (r+2) → ℕ) : Fin (r+1) → ℕ := fun i => m i.succ

theorem flagSteps_monotone {m : Fin (r+1) → ℕ} {W : RatSpace n} {F : Fin r → RatSpace n}
    (h : flagSteps m W F) : Monotone (Fin.cons W F : Fin (r+1) → RatSpace n) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  rw [Fin.cons_succ]
  exact (h i).1

theorem flagSteps_cons {m : Fin (r+2) → ℕ} {W U : RatSpace n} {F : Fin r → RatSpace n}
    (h : W ≤ U) (hd : finrank ℚ U = finrank ℚ W + m 0)
    (ht : flagSteps (chainTail m) U F) :
    flagSteps m W (Fin.cons U F) := by
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨h,hd⟩
  | succ i =>
    simp only [Fin.castSucc_succ, Fin.cons_succ]
    exact ht i

theorem chainHeight_pos (m : Fin (r+1) → ℕ) (F : Fin r → RatSpace n) :
    0 < chainHeight m F := Finset.prod_pos fun _ _ => pow_pos (rationalHeight_pos _) _

theorem chainHeight_cons (m : Fin (r+2) → ℕ) (U : RatSpace n) (F : Fin r → RatSpace n) :
    chainHeight m (Fin.cons U F) =
      rationalHeight U ^ (m 0 + chainTail m 0) * chainHeight (chainTail m) F := by
  rw [chainHeight, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, Fin.castSucc_succ, chainHeight, chainTail]

theorem chainTailSum_eq (m : Fin (r+2) → ℕ) :
    chainTailSum m = chainTail m 0 + chainTailSum (chainTail m) := by
  rw [chainTailSum, Fin.sum_univ_succ]
  rfl

theorem chainTailSum_pos {m : Fin (r+2) → ℕ} (hm : ∀ i, 0 < m i) :
    0 < chainTailSum m := by
  rw [chainTailSum_eq]
  exact Nat.add_pos_left (hm _) _

theorem chainHeight_le (m : Fin (r+1) → ℕ) (F : Fin r → RatSpace n) {R : ℝ}
    (h : ∀ i, rationalHeight (F i) ≤ R) :
    chainHeight m F ≤ R ^ (∑ i : Fin r, (m i.castSucc + m i.succ)) := by
  rw [chainHeight, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (rationalHeight_pos _).le _)
    (fun i _ => pow_le_pow_left₀ (rationalHeight_pos _).le (h i) _)

end
end Matrices
