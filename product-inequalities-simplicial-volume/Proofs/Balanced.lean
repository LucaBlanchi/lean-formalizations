module

public import Proofs.Round

@[expose] public section
open Finset Equiv
namespace ProductVolume.Round
noncomputable section
variable {N : ℕ}

theorem row_upper (i : Fin N) :
    row (N/2) i = if N % 2 = 1 then 0 else if i.val < N/2 then 1 else -1 := by
  rw [row_formula]
  split_ifs
  · have e : 2 * min (N-1-i.val) (N/2) + i.val =
      2 * min i.val (N/2) + (N-1-i.val) := by omega
    have e' : 2 * (↑(min (N-1-i.val) (N/2)) : ℝ) + i.val =
      2 * ↑(min i.val (N/2)) + ↑(N-1-i.val) := by exact_mod_cast e
    linarith
  · have e : 2 * min (N-1-i.val) (N/2) + i.val =
      2 * min i.val (N/2) + (N-1-i.val) + 1 := by omega
    have e' : 2 * (↑(min (N-1-i.val) (N/2)) : ℝ) + i.val =
      2 * ↑(min i.val (N/2)) + ↑(N-1-i.val) + 1 := by exact_mod_cast e
    linarith
  · have e : 2 * min (N-1-i.val) (N/2) + i.val + 1 =
      2 * min i.val (N/2) + (N-1-i.val) := by omega
    have e' : 2 * (↑(min (N-1-i.val) (N/2)) : ℝ) + i.val + 1 =
      2 * ↑(min i.val (N/2)) + ↑(N-1-i.val) := by exact_mod_cast e
    linarith

theorem row_lower (i : Fin N) : row ((N-1)/2) i = -row (N/2) i := by
  rw [row_formula,row_formula]
  have e : 2 * min (N-1-i.val) (N/2) + 2 * min (N-1-i.val) ((N-1)/2) + 2*i.val =
      2 * min i.val (N/2) + 2 * min i.val ((N-1)/2) + 2*(N-1-i.val) := by omega
  have e' : 2 * (↑(min (N-1-i.val) (N/2)) : ℝ) + 2 * ↑(min (N-1-i.val) ((N-1)/2)) + 2*i.val =
      2 * ↑(min i.val (N/2)) + 2 * ↑(min i.val ((N-1)/2)) + 2*↑(N-1-i.val) := by exact_mod_cast e
  linarith

theorem row_sq (t : ℕ) (ht : t = N/2 ∨ t = (N-1)/2) (i : Fin N) :
    row t i * row t i = (↑((N-1) % 2) : ℝ) := by
  rcases ht with rfl|rfl
  · rw [row_upper]
    split_ifs
    · rw [show (N-1)%2=0 by omega]; norm_num
    all_goals rw [show (N-1)%2=1 by omega]; norm_num
  · rw [row_lower,neg_mul_neg,row_upper]
    split_ifs
    · rw [show (N-1)%2=0 by omega]; norm_num
    all_goals rw [show (N-1)%2=1 by omega]; norm_num

def balanced (i j : Fin N) := (signEdge (N/2) i j + signEdge ((N-1)/2) i j) / 2

theorem balanced_zero (i : Fin N) : balanced i i = 0 := by simp [balanced,signEdge]

theorem balanced_skew (i j : Fin N) : balanced i j = -balanced j i := by
  unfold balanced
  rw [se_skew _ i j,se_skew _ i j]
  ring

theorem balanced_abs (i j : Fin N) : |balanced i j| ≤ 1 := by
  by_cases e : i = j
  · simp [e,balanced_zero]
  unfold balanced
  rcases se_unit (N/2) i j e with h|h <;> rcases se_unit ((N-1)/2) i j e with h'|h' <;>
    rw [h,h'] <;> norm_num

theorem balanced_sum (i : Fin N) : ∑ j : Fin N, balanced i j = 0 := by
  simp only [balanced,div_eq_mul_inv,← sum_mul,sum_add_distrib]
  change (row _ i + row _ i) * 2⁻¹ = 0
  rw [row_lower,add_neg_cancel,zero_mul]

end
end ProductVolume.Round
