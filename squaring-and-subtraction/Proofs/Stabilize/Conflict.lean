module

public import Proofs.Stabilize.Strip
public import Proofs.Stabilize.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A nonzero rational natural logarithm cannot come from a dyadic
binary logarithm after conversion of bases. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Topology Polynomial

variable {v : ℝ} {M c : ℕ}

lemma impossible (h : DyadicLog v) (_p : 0 < M) (q : 0 < c)
    (e : v * (M * Real.log 2) = c) : False := by
  obtain ⟨m,k,r,rfl⟩ := h
  have eq : Real.log ((m^M:ℕ):ℝ) = ((c*2^k:ℕ):ℝ) := by
    rw [Nat.cast_pow,Real.log_pow]
    unfold lg Real.logb at e
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    field_simp at e
    push_cast
    linarith
  apply exp_ne_nat (by positivity : 0 < c*2^k) (m^M)
  rw [←eq,Real.exp_log (by positivity)]

lemma conflict {y s q : Seq} {z : ℕ → ℝ} (p : 0 < M) (r : 0 < c)
    (ctrl : Controlled y s q)
    (l : Lim (fun n => z n - zoom y s q n) 0)
    (m : Lim (fun n => z n * (M * Real.log 2)) c) : False := by
  have pos : 0 < M * Real.log 2 := mul_pos (by positivity) (Real.log_pos (by norm_num))
  have a := m.sub (l.mul_const (M * Real.log 2))
  rw [zero_mul,sub_zero] at a
  have t : Lim (zoom y s q) (c / (M * Real.log 2)) := by
    refine (a.div_const _).congr' (Eventually.of_forall fun _ => ?_)
    field_simp;ring
  obtain ⟨w,hw,tw⟩ := ctrl _ (t.eventually (ge_mem_nhds (lt_add_one _)))
  exact impossible hw p r (by rw [tendsto_nhds_unique tw t,div_mul_cancel₀ _ pos.ne'])

lemma conflict_strip {p : ℤ[X]} {t y x u s : Seq} {L C : ℕ} {S : ℕ → Prop}
    {D : ℕ → ℝ} {a : ℝ} (hp : p.Monic) (hd : 0 < p.natDegree) (g : Large t)
    (len : ∀ᶠ n in F, length (y n) ≤ t n+C)
    (lo : ∀ᶠ n in F, tower (t n)^p.natDegree ≤ y n)
    (hi : ∀ᶠ n in F, y n < input p (t n))
    (hm : 0 < M) (f : Fit (cut t L) D v x s S a u)
    (eq : ∀ᶠ n in F, (raw x s n - a*D n) * M =
      (lg (input p (t n))-lg (y n))/2^t n) : False := by
  obtain ⟨j,k,c,hc,h⟩ := strip hp hd g len lo hi
  have b := mag_moderate t L j k
  refine conflict (z:=fun n => (raw x s n - a*D n)*2^mag t j k n)
    hm hc (f.control _ b) (f.error _ b) (h.congr' ?_)
  filter_upwards [eq] with n hn
  unfold refined tower mag
  push_cast
  rw [eq_div_iff (by positivity)] at hn
  rw [←hn,pow_add,mul_comm k,pow_mul]
  ring

end AMC.Stabilize
