module

public import Proofs.Stabilize.Dominant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Equally large terms must both be retained. Comparing ratios shows
that the logarithmic error in their sum stays between the two errors. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Topology

lemma ratio_lower {x y u v : ℕ} (p : 0 < x) (q : 0 < y) (r : 0 < u) (s : 0 < v)
    (h : lg x - lg u ≤ lg y - lg v) :
    lg x - lg u ≤ lg (x+y) - lg (u+v) := by
  have e : x*v ≤ y*u := by
    refine raw_le (i:=0) (by positivity) ?_ (by positivity)
    rw [lg_prod p s,lg_prod q r,pow_zero,div_one,div_one];linarith
  have f : x*(u+v) ≤ (x+y)*u := by rw [mul_add,add_mul];omega
  have g := lg_mono (by positivity) f
  rw [lg_prod p (by positivity),lg_prod (by positivity) r] at g
  linarith

lemma ratio_upper {x y u v : ℕ} (p : 0 < x) (q : 0 < y) (r : 0 < u) (s : 0 < v)
    (h : lg x - lg u ≤ lg y - lg v) :
    lg (x+y) - lg (u+v) ≤ lg y - lg v := by
  have e := ratio_lower s r q p (by linarith)
  rw [add_comm v,add_comm y] at e
  linarith

def err (D : ℕ → ℝ) (x u s q : Seq) (a : ℝ) (n : ℕ) :=
  (raw x s n - a*D n) * 2^q n - zoom u s q n

lemma err_eq (D : ℕ → ℝ) (x u s q : Seq) (a : ℝ) (n : ℕ) :
    err D x u s q a n = ((lg (x n) - lg (u n))/2^s n - a*D n)*2^q n := by
  unfold err raw zoom
  rw [sub_div];ring

variable {x y u v s q : Seq} {D : ℕ → ℝ} {a : ℝ}

lemma sum_error_ordered (p : ∀ᶠ n in F, 0 < x n) (p' : ∀ᶠ n in F, 0 < y n)
    (r : ∀ᶠ n in F, 0 < u n) (r' : ∀ᶠ n in F, 0 < v n)
    (e : ∀ᶠ n in F, lg (x n)-lg (u n) ≤ lg (y n)-lg (v n))
    (l : Lim (err D x u s q a) 0) (m : Lim (err D y v s q a) 0) :
    Lim (err D (fun n => x n+y n) (fun n => u n+v n) s q a) 0 := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l m ?_ ?_ <;>
    filter_upwards [p,p',r,r',e] with n b c d f h <;> rw [err_eq,err_eq] <;>
    apply mul_le_mul_of_nonneg_right _ (by positivity) <;>
    apply sub_le_sub_right <;> apply div_le_div_of_nonneg_right _ (by positivity)
  · exact ratio_lower b c d f h
  exact ratio_upper b c d f h

lemma sum_error (p : ∀ᶠ n in F, 0 < x n) (p' : ∀ᶠ n in F, 0 < y n)
    (r : ∀ᶠ n in F, 0 < u n) (r' : ∀ᶠ n in F, 0 < v n)
    (l : Lim (err D x u s q a) 0) (m : Lim (err D y v s q a) 0) :
    Lim (err D (fun n => x n+y n) (fun n => u n+v n) s q a) 0 := by
  rcases split_event (fun n => lg (x n)-lg (u n) ≤ lg (y n)-lg (v n)) with h|h
  · exact sum_error_ordered p p' r r' h l m
  simpa only [add_comm] using sum_error_ordered p' p r' r
    (h.mono fun _ e => le_of_not_ge e) m l

lemma add_limit (p : ∀ᶠ n in F, 0 < x n) (p' : ∀ᶠ n in F, 0 < y n)
    (g : Large s) {b : ℝ} (l : Lim (raw x s) a) (m : Lim (raw y s) b) (h : b ≤ a) :
    Lim (raw (fun n => x n+y n) s) a := by
  have up := (l.max m).add (tiny g)
  rw [max_eq_left h,add_zero] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l up ?_ ?_
  · filter_upwards [p] with n pn
    exact div_le_div_of_nonneg_right (lg_mono pn (Nat.le_add_right _ _)) (by positivity)
  filter_upwards [p,p'] with n pn qn
  unfold raw
  rcases le_total (y n) (x n) with e|e
  · have u := lg_mono (by omega) (by omega : x n+y n ≤ x n*2)
    rw [lg_prod pn (by decide),lg_two] at u
    exact le_trans (by rw [←add_div];exact div_le_div_of_nonneg_right u (by positivity) :
      lg (x n+y n)/2^s n ≤ lg (x n)/2^s n + 1/2^s n) (add_le_add (le_max_left _ _) le_rfl)
  have u := lg_mono (by omega) (by omega : x n+y n ≤ y n*2)
  rw [lg_prod qn (by decide),lg_two] at u
  exact le_trans (by rw [←add_div];exact div_le_div_of_nonneg_right u (by positivity) :
    lg (x n+y n)/2^s n ≤ lg (y n)/2^s n + 1/2^s n) (add_le_add (le_max_right _ _) le_rfl)

end AMC.Stabilize
