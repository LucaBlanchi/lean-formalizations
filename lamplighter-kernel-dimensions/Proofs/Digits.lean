module

public import Proofs.Projection
public import Proofs.Model
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace LampKernel

open Classical Filter Finset
open scoped Topology

/-- Binary expansion of 8x. At x = 1/8 every bit is one. -/
def state (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => 2 * state x n - if 1/16 ≤ state x n then 1/8 else 0

def bits (x : ℝ) (n : ℕ) := decide (1/16 ≤ state x n)

theorem state_bound {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) (1/8)) (n : ℕ) :
    state x n ∈ Set.Icc (0 : ℝ) (1/8) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ih
    rw [state]
    split <;> constructor <;> linarith

theorem digits_partial (x : ℝ) (N : ℕ) :
    (∑ n ∈ range N, (Deck.model (bits x)).contribution n) =
      (x : ℂ) - (state x N : ℂ) * (2 : ℂ)⁻¹ ^ N := by
  induction N with
  | zero => simp [state]
  | succ N ih =>
    rw [sum_range_succ, ih, state]
    change _ + (if bits x N then (4 : ℂ)⁻¹ * System.weight N else 0) = _
    simp only [bits, decide_eq_true_eq]
    by_cases h : 1/16 ≤ state x N
    · rw [ite_eq_left h, ite_eq_left h, System.weight, pow_add, pow_succ]; push_cast
      ring
    · rw [ite_eq_right h, ite_eq_right h, pow_succ]; push_cast
      ring

theorem digits_limit {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) (1/8)) :
    Tendsto (fun N => ∑ n ∈ range N, (Deck.model (bits x)).contribution n) atTop
      (𝓝 (x : ℂ)) := by
  simp only [digits_partial]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have r := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (show (2 : ℝ)⁻¹ < 1 by norm_num)
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) r
  obtain ⟨hl,hu⟩ := state_bound h i
  simp only [sub_right_comm (x : ℂ) _ (x : ℂ), sub_self, zero_sub, norm_neg, norm_mul,
    norm_pow, norm_inv, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
  exact mul_le_of_le_one_left (by positivity) (by linarith)

end LampKernel
