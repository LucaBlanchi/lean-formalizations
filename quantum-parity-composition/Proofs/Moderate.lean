module
public import Proofs.TailLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Strict binomial tails in the moderate deviation range. -/
@[expose] public section
noncomputable section
namespace ParityComposition
namespace Code
open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] [DecidableEq A] {q r j : ℕ}
variable {D C H : Finset (Finset A)}


open Real Filter Topology

abbrev cost (s : ℕ → ℝ) (n : ℕ) := (s n)^2 / n

structure Scenario (s : ℕ → ℝ) : Prop where
  big : Tendsto s atTop atTop
  small : Tendsto (fun n => s n / n) atTop (𝓝 0)
  diverge : Tendsto (cost s) atTop atTop
  negligible : Tendsto (fun n : ℕ => log n / cost s n) atTop (𝓝 0)

variable {s : ℕ → ℝ} {a q : ℕ → ℕ} {c : ℝ}

theorem prepare (b : Tendsto (fun n : ℕ => s n / √(n*log n)) atTop atTop)
    (u : Tendsto (fun n : ℕ => s n / n) atTop (𝓝 0)) : Scenario s := by
  have n' : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have l : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp n'
  have r := tendsto_sqrt_atTop.comp (n'.atTop_mul_atTop₀ l)
  have f : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) ∧ 0 < log n :=
    (n'.eventually (eventually_gt_atTop 0)).and (l.eventually (eventually_gt_atTop 0))
  have g : Tendsto (fun n => cost s n / log n) atTop atTop := by
    refine (b.atTop_mul_atTop₀ b).congr' ?_
    filter_upwards [f] with n hn
    simp only [cost,div_mul_div_comm,Real.mul_self_sqrt (mul_pos hn.1 hn.2).le,sq]
    ring
  refine ⟨(b.atTop_mul_atTop₀ r).congr' ?_,u,(g.atTop_mul_atTop₀ l).congr' ?_,?_⟩
  · filter_upwards [f] with n hn
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (mul_pos hn.1 hn.2)).ne'
  · filter_upwards [f] with n hn; exact div_mul_cancel₀ _ hn.2.ne'
  exact (tendsto_const_nhds (x:=(1:ℝ))).div_atTop g |>.congr'
    (Eventually.of_forall (fun n => by simp))

theorem negligible_log (h : Scenario s) (ha : ∀ᶠ n in atTop, a n ≤ n) :
    Tendsto (fun n => log (a n+1:ℝ) / cost s n) atTop (𝓝 0) := by
  have k := ((tendsto_const_nhds (x:=log 2)).div_atTop h.diverge).add h.negligible
  rw [zero_add] at k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k ?_ ?_
  · filter_upwards with n
    exact div_nonneg (Real.log_nonneg (by simp)) (by unfold cost;positivity)
  filter_upwards [ha,eventually_ge_atTop 1] with n g l
  rw [← add_div,← log_mul (by norm_num) (by positivity)]
  exact div_le_div_of_nonneg_right (log_le_log (by positivity)
    (by exact_mod_cast (show a n+1 ≤ 2*n by omega))) (by unfold cost;positivity)

theorem estimate (h : Scenario s) (v : Tendsto (fun n => (a n:ℝ)/n) atTop (𝓝 1))
    (w : ∀ᶠ n in atTop, a n ≤ n ∧ a n ≤ 2*q n ∧ q n < a n ∧
      2*(q n:ℝ)-a n = c*s n) :
    Tendsto (fun n => -log (tail (a n) (q n))/cost s n) atTop (𝓝 (c^2/2)) := by
  have f := (h.big.eventually (eventually_gt_atTop 0)).and (eventually_gt_atTop (0:ℕ))
  have t : Tendsto (fun n => (q n:ℝ)/n) atTop (𝓝 (1/2)) := by
    have e := (v.add (h.small.const_mul c)).div_const (2:ℝ)
    rw [mul_zero,add_zero] at e
    refine e.congr' ?_
    filter_upwards [w] with n g
    rw [← mul_div_assoc,← g.2.2.2];ring
  have b : Tendsto (fun n => (q n+1:ℝ)/n) atTop (𝓝 (1/2)) := by
    have e := t.add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at e
    exact e.congr' (Eventually.of_forall fun _ => (add_div _ _ _).symm)
  have d : Tendsto (fun n => (a n - q n:ℝ)/n) atTop (𝓝 (1/2)) := by
    have e := v.sub t
    norm_num at e
    exact e.congr' (Eventually.of_forall fun _ => (sub_div _ _ _).symm)
  have z := negligible_log h (w.mono (fun _ g => g.1))
  have x := ((tendsto_const_nhds (x:=c^2)).div (b.const_mul 4) (by norm_num)).sub z
  have y := ((((tendsto_const_nhds (x:=c)).add
    ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop h.big)).pow 2).div
    (d.const_mul 4) (by norm_num)).add z
  simp only [Pi.div_def] at x y
  norm_num at x y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' x y ?_ ?_
  · filter_upwards [w,f] with n g k
    have e := div_le_div_of_nonneg_right (log_tail g.2.1 g.2.2.1).2.1
      (show 0 ≤ cost s n by unfold cost; positivity)
    refine le_trans (le_of_eq ?_) e
    rw [g.2.2.2,sub_div]
    have := k.1
    have := k.2
    unfold cost
    field_simp
  filter_upwards [w,f] with n g k
  have e := div_le_div_of_nonneg_right (log_tail g.2.1 g.2.2.1).2.2
    (show 0 ≤ cost s n by unfold cost; positivity)
  refine e.trans_eq ?_
  rw [g.2.2.2,add_div]
  have := k.1
  have := k.2
  have z' : 0 < (a n:ℝ)-q n := sub_pos.mpr (by exact_mod_cast g.2.2.1)
  unfold cost
  field_simp

end Code
end ParityComposition
