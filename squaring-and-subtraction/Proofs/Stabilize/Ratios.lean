module

public import Proofs.Stabilize.Refine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The first differing digit gives the asymptotic size of the gap
between the prefix and the target. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Set Topology Polynomial

variable {p : ℤ[X]} {t y : Seq} {C j b c W : ℕ}

lemma small_fraction {U : Seq} (g : Large U) (x : ℝ) :
    Lim (fun n => x/(U n:ℝ)) 0 :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp g)

lemma digit_error {x y U T : ℕ} (u : W ≤ U) (p : 0 < U) (e : T = U^2)
    (h : |(x:ℤ) - y - c*(T:ℤ)^b| * T ≤ 2*((W:ℤ)+U)*(T:ℤ)^b) :
    |((x:ℝ)-y)/T^b - c| ≤ 4/(U:ℝ) := by
  have r : |(x:ℝ) - y - c*(T:ℝ)^b| * T ≤ 2*((W:ℝ)+U)*(T:ℝ)^b := by exact_mod_cast h
  have pt : 0 < (T:ℝ) := by rw [e];positivity
  rw [show ((x:ℝ)-y)/T^b - c = ((x:ℝ)-y - c*T^b)/T^b by field_simp,abs_div,abs_of_pos (by positivity : 0 < (T:ℝ)^b)]
  have l : 2*((W:ℝ)+U) ≤ 4*U := by linarith [show (W:ℝ) ≤ U by exact_mod_cast u]
  have z := r.trans (mul_le_mul_of_nonneg_right l (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (U:ℝ))
  have pow : (T:ℝ) = U^2 := by exact_mod_cast e
  conv_lhs => rw [mul_assoc,←sq,←pow]
  linarith

lemma digit_limit (g : Large t) (h : ∀ᶠ n in F,
      |(input p (t n) : ℤ) - y n - c*(refined t j n:ℤ)^b| * refined t j n ≤
        2*((W:ℤ) + refined t (j+1) n)*(refined t j n:ℤ)^b) :
    Lim (fun n => ((input p (t n):ℝ)-y n)/(refined t j n:ℝ)^b) c := by
  have f := small_fraction (refined_large g (j+1)) 4
  have l := (tendsto_const_nhds (x:=(c:ℝ))).sub f
  have r := (tendsto_const_nhds (x:=(c:ℝ))).add f
  rw [sub_zero] at l
  rw [add_zero] at r
  have a : ∀ᶠ n in F,
      |((input p (t n):ℝ)-y n)/(refined t j n:ℝ)^b - c| ≤ 4/(refined t (j+1) n:ℝ) := by
    filter_upwards [h,g.eventually (eventually_gt_atTop j),
      (refined_large g (j+1)).eventually (eventually_gt_atTop W)] with n hn tn u
    exact digit_error u.le (by omega) (refined_square t j n tn) hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l r ?_ ?_ <;>
    filter_upwards [a] with n hn <;> linarith [(abs_le.mp hn).1,(abs_le.mp hn).2]

lemma input_ratio (hp : p.Monic) (hd : 0 < p.natDegree) (g : Large t)
    (l : ∀ᶠ n in F, tower (t n)^p.natDegree ≤ input p (t n)) (j : ℕ) :
    Lim (fun n => (input p (t n):ℝ)/(refined t j n:ℝ)^(p.natDegree * 2^j)) 1 := by
  have f := (tendsto_const_nhds (x:=(1:ℝ))).add (small_fraction (refined_large g 2) 1)
  rw [add_zero] at f
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds f ?_ ?_ <;>
    filter_upwards [l,g.eventually (eventually_ge_atTop j),g.eventually (poly_bounds hp hd)]
      with n ln tn pn <;>
    unfold refined <;>
    rw [mul_comm,pow_mul,←Nat.cast_pow,←tower_add,Nat.sub_add_cancel tn,←Nat.cast_pow]
  · have := tower_big (t n)
    exact (one_le_div (by positivity)).mpr (by exact_mod_cast ln)
  have := tower_big (t n)
  have := tower_big (t n-2)
  have u : (input p (t n):ℝ)*tower (t n-2) <
      (↑(tower (t n)^p.natDegree):ℝ)*(tower (t n-2)+1) := by exact_mod_cast pn.2.2.2
  field_simp
  linarith

end AMC.Stabilize
