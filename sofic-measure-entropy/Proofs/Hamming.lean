module

public import Proofs.Fibres
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace SoficEntropy

open Classical Finset

variable {V A : Type} [Fintype V] [Fintype A]

def mismatch (x y : V → A) := (univ.filter fun i => x i ≠ y i).card

def ball (x : V → A) (j : ℕ) := univ.filter (fun y => mismatch x y ≤ j)

lemma hamming_sum (x : V → A) (t : ℝ) (ht : 0 ≤ t) :
    ∑ y, t ^ mismatch x y ≤ (1 + Fintype.card A * t) ^ Fintype.card V := by
  let f (i : V) (a : A) := if x i ≠ a then t else (1:ℝ)
  have he (y : V → A) : t ^ mismatch x y = ∏ i, f i (y i) := by
    simp [mismatch,f,Finset.prod_ite]
  simp only [he]
  rw [← Fintype.prod_sum (κ:=fun _ => A) f]
  have hs (i : V) : ∑ a, f i a ≤ 1 + Fintype.card A * t := by
    calc
      _ ≤ ∑ a, ((if x i = a then 1 else 0)+t) := by
        apply sum_le_sum
        intro a _
        by_cases h : x i = a <;> simp [f,h,ht]
      _ = _ := by simp [sum_add_distrib]
  exact (Finset.prod_le_prod₀ (s:=univ) (f:=fun i => ∑ a, f i a) (fun i _ => sum_nonneg fun a _ => by
    unfold f; split <;> simp [ht]) (fun i _ => hs i)).trans_eq (by simp)

theorem ball_bound (x : V → A) (j : ℕ) (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) :
    Real.log (ball x j).card ≤ (Fintype.card V:ℝ) * (Fintype.card A * t) - j * Real.log t := by
  have hc : 0 < ((ball x j).card:ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (show (ball x j).Nonempty from ⟨x,by simp [ball,mismatch]⟩))
  have he : (ball x j).card * t^j ≤ (1 + Fintype.card A * t) ^ Fintype.card V := by
    calc
      _ = ∑ _y ∈ ball x j, t ^ j := by simp
      _ ≤ ∑ y ∈ ball x j, t ^ mismatch x y := by
        apply Finset.sum_le_sum
        intro y hy
        exact pow_le_pow_of_le_one h0.le h1 (mem_filter.mp hy).2
      _ ≤ ∑ y, t ^ mismatch x y := sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := hamming_sum x t h0.le
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_mul hc.ne' (pow_ne_zero _ h0.ne'),Real.log_pow,Real.log_pow] at hl
  have ha := Real.log_le_sub_one_of_pos (show 0 < 1 + Fintype.card A * t by positivity)
  rw [add_sub_cancel_left] at ha
  exact le_sub_iff_add_le.mpr (hl.trans (mul_le_mul_of_nonneg_left ha (by positivity)))

end SoficEntropy
