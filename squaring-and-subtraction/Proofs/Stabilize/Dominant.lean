module

public import Proofs.Stabilize.Shorten
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! At a late addition, a strictly smaller leading exponent has
negligible effect even at any fixed power of the tower at the cut. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Topology

def Moderate (d q : Seq) : Prop := ∃ K : ℕ, ∀ᶠ n in F, q n ≤ 2^(d n+K)

variable {x y d s q : Seq} {a b : ℝ}

lemma raw_lt {x y i : ℕ} (p : 0 < x) (h : x < y) : lg x / 2^i < lg y / 2^i :=
  div_lt_div_of_pos_right (Real.logb_lt_logb (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast p) (by exact_mod_cast h)) (by positivity)

lemma raw_le {x y i : ℕ} (_p : 0 < x) (h : lg x / 2^i ≤ lg y / 2^i) (r : 0 < y) : x ≤ y := by
  by_contra! e
  exact h.not_gt (raw_lt r e)

lemma gap (l : Lim (raw x s) a) (m : Lim (raw y s) b) (h : b < a)
    (p : ∀ᶠ n in F, 0 < x n) (r : ∀ᶠ n in F, 0 < y n)
    (g : Large (fun n => s n-d n)) (u : Moderate d q) :
    ∀ᶠ n in F, y n * 2^q n ≤ x n := by
  obtain ⟨K,bnd⟩ := u
  have sm := subtract_const g K
  have z := m.add (tiny sm)
  rw [add_zero] at z
  filter_upwards [z.eventually_lt l h,p,r,bnd,sm.eventually (eventually_gt_atTop 0)]
    with n e pn rn bn sn
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bn)) ?_
  refine raw_le (i:=s n) (by positivity) (le_trans ?_ e.le) pn
  rw [lg_prod rn (by positivity),lg_pow,lg_two,mul_one,add_div]
  push_cast
  refine add_le_add le_rfl ?_
  unfold cut at *
  rw [←scale_eq (by omega : d n + K ≤ s n),div_self (by positivity)]

lemma ln_div_bound {x y : ℕ} (p : 0 < x) :
    (lg (x+y)-lg x)*Real.log 2 ≤ y/(x:ℝ) := by
  have u := Real.log_le_sub_one_of_pos
    (by positivity : 0 < ((x:ℝ)+y)/x)
  rw [Real.log_div (by positivity) (by positivity)] at u
  unfold lg Real.logb
  rw [Nat.cast_add,←sub_div,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  refine u.trans ?_
  field_simp
  linarith

lemma large_of_gap (h : Large (fun n => s n-d n)) : Large s :=
  tendsto_atTop_mono (fun _ => Nat.sub_le _ _) h

lemma negligible (l : Lim (raw x s) a) (m : Lim (raw y s) b) (h : b < a)
    (p : ∀ᶠ n in F, 0 < x n) (r : ∀ᶠ n in F, 0 < y n)
    (g : Large (fun n => s n-d n)) (u : Moderate d q) :
    Lim (fun n => (raw (fun j => x j+y j) s n - raw x s n) * 2^q n) 0 := by
  have ub := vanishing (tendsto_const_nhds (x:=(1:ℝ)/Real.log 2)) (large_of_gap g)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ub ?_ ?_
  · filter_upwards [p] with n pn
    exact mul_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right
      (lg_mono pn (Nat.le_add_right _ _)) (by positivity))) (by positivity)
  filter_upwards [gap l m h p r g u,p] with n hn pn
  have cnt : (y n:ℝ)*2^q n ≤ x n := by exact_mod_cast hn
  have t := mul_le_mul_of_nonneg_right (ln_div_bound (y:=y n) pn) (by positivity : 0 ≤ (2:ℝ)^q n)
  have e : (y n:ℝ)/x n *2^q n ≤ 1 := by field_simp;exact cnt
  have w := t.trans e
  change (_ - _) * _ ≤ (1/Real.log 2)/2^s n
  unfold raw
  rw [←sub_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  linarith

end AMC.Stabilize
