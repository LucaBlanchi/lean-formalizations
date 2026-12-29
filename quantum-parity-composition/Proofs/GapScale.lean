module
public import Proofs.Moderate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The small tail controls the excluded shifts; logarithmic losses disappear at this scale. -/
@[expose] public section
noncomputable section
namespace ParityComposition
namespace Code
open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] [DecidableEq A] {q r j : ℕ}
variable {D C H : Finset (Finset A)}


open Real Filter Topology
variable {s p t u : ℕ → ℝ} {a : ℕ → ℕ}

theorem thresholds (h : Scenario s)
    (l : Tendsto (fun n => -log (p n)/cost s n) atTop (𝓝 (1/2)))
    (y : Tendsto (fun n => -log (t n)/cost s n) atTop (𝓝 (9/2)))
    (e : ∀ᶠ n in atTop, 0 < p n ∧ 0 < t n) :
    ∀ᶠ n in atTop, p n ≤ 1/2 ∧ 16*(n:ℝ)*t n ≤ p n^2 := by
  have v := ((tendsto_const_nhds (x:=-log (1/2))).div_atTop h.diverge).eventually_lt l (by norm_num)
  have f := (h.negligible.add ((tendsto_const_nhds (x:=log 16)).div_atTop h.diverge)).add
    (l.const_mul 2)
  have d := f.eventually_lt y (by norm_num)
  filter_upwards [e,v,d,h.diverge.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n b g a z k
  constructor
  · apply (log_le_log_iff b.1 (by norm_num)).mp
    rw [div_lt_div_iff_of_pos_right z] at g
    linarith
  apply (log_le_log_iff (by have := b.2; positivity) (pow_pos b.1 2)).mp
  rw [log_mul (by positivity) b.2.ne',log_mul (by positivity) (by positivity),log_pow]
  rw [← mul_div_assoc,← add_div,← add_div,div_lt_div_iff_of_pos_right z] at a
  push_cast;linarith

theorem error_exp (h : Scenario s)
    (l : Tendsto (fun n => -log (p n)/cost s n) atTop (𝓝 (1/2)))
    (e : ∀ᶠ n in atTop, 0 < p n ∧ 0 < a n ∧ a n ≤ n ∧
      p n^2/(8*a n:ℝ)^2 ≤ u n ∧ u n ≤ 4*p n^2) :
    Tendsto (fun n => -log (u n)/cost s n) atTop (𝓝 1) := by
  have r := (l.const_mul 2).sub ((tendsto_const_nhds (x:=log 4)).div_atTop h.diverge)
  have d := (l.const_mul 2).add ((((tendsto_const_nhds (x:=log 8)).div_atTop h.diverge).add
    h.negligible).const_mul 2)
  norm_num at r d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' r d ?_ ?_
  · filter_upwards [e,h.diverge.eventually (eventually_gt_atTop 0)] with n g k
    obtain ⟨p₁,z,_,v,w⟩ := g
    have j := log_le_log (lt_of_lt_of_le (by positivity) v) w
    rw [log_mul (by norm_num) (by positivity),log_pow] at j
    rw [← mul_div_assoc,← sub_div,div_le_div_iff_of_pos_right k]
    push_cast at j;linarith
  filter_upwards [e,h.diverge.eventually (eventually_gt_atTop 0)] with n g k
  obtain ⟨p₁,z,b,v,_⟩ := g
  have j := log_le_log (by positivity) v
  rw [log_div (by positivity) (by positivity),log_pow,log_pow,log_mul
    (by norm_num) (by positivity)] at j
  rw [← add_div,← mul_div_assoc,← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right k]
  push_cast at j
  linarith [log_le_log (show (0:ℝ) < a n by positivity)
    (Nat.cast_le.mpr b : (a n:ℝ) ≤ n)]

end Code
end ParityComposition
