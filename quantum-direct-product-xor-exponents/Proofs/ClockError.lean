module

public import Proofs.Calibration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Energy stability against a prescribed memory trajectory. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers
open scoped Classical
variable {X A W : Type} [Fintype W] {enc : X → Cube A} (C : Clock enc)
  {T : ℕ} {u v w : Vec W} {s a b : Signal}

def mag (v : Vec W) := Real.sqrt (dot v v)

theorem mag_nonneg (v : Vec W) : 0 ≤ mag v := Real.sqrt_nonneg _
theorem mag_sq (v : Vec W) : mag v ^ 2 = dot v v := Real.sq_sqrt (dot_nonneg _)
theorem mag_triangle (u v : Vec W) : mag (u+v) ≤ mag u + mag v := by
  have h : dot u v ≤ mag u * mag v := by
    have e : (dot u v)^2 ≤ (mag u*mag v)^2 := by rw [mul_pow,mag_sq,mag_sq];exact dot_bound _ _
    exact (le_abs_self _).trans ((sq_le_sq.mp e).trans
      (abs_of_nonneg (mul_nonneg (mag_nonneg _) (mag_nonneg _))).le)
  rw [← Real.sqrt_sq (show 0 ≤ mag u+mag v from add_nonneg (mag_nonneg _) (mag_nonneg _))]
  apply Real.sqrt_le_sqrt
  rw [addition,add_right,add_right,dot_comm v u]
  nlinarith only [h,mag_sq u,mag_sq v]

theorem mag_scale (c : ℝ) (v : Vec W) : mag (c • v) = |c| * mag v := by
  unfold mag
  rw [dot_scale,scale_right,←mul_assoc,←sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

def size (T : ℕ) (s : Signal) := mag (samples T s)

theorem size_nonneg (T : ℕ) (s : Signal) : 0 ≤ size T s := mag_nonneg _
theorem size_sq (T : ℕ) (s : Signal) : size T s ^ 2 = power T s := by
  rw [size,mag_sq,samples_power]

theorem size_triangle (s a b : Signal) :
    size T (s-b) ≤ size T (s-a) + size T (a-b) := by
  have h := mag_triangle (samples T (s-a)) (samples T (a-b))
  have e : samples T (s-a)+samples T (a-b) = samples T (s-b) := by ext;simp [samples]
  rw [e] at h;exact h

theorem size_stable (x : X) (s a : Signal) :
    size T (C.output x s - C.output x a) ≤ size T (s-a) := by
  apply le_of_sq_le_sq _ (size_nonneg T _)
  rw [size_sq,size_sq]
  exact C.stable _ _ _ _

def advanceOut (x : X) (s : Signal) (m : ℕ → Vec C.Mem) : Signal :=
  fun i => (C.step x (s i) (m i)).1

def advanceErr (x : X) (s : Signal) (m : ℕ → Vec C.Mem) (i : ℕ) :=
  (C.step x (s i) (m i)).2 - m (i+1)

theorem perturb_energy (x : X) (s : Signal) (m : ℕ → Vec C.Mem) (hm : m 0 = 0) (t : ℕ) :
    power t (C.output x s - C.advanceOut x s m) +
      dot (C.mem x s t - m t) (C.mem x s t - m t) ≤
      (∑ i ∈ range t,mag (C.advanceErr x s m i))^2 := by
  induction t with
  | zero => simp [mem,hm,power]
  | succ t ih =>
    let E := ∑ i ∈ range t,mag (C.advanceErr x s m i)
    let e := C.advanceErr x s m t
    let u := C.mem x s (t+1) - (C.step x (s t) (m t)).2
    have hE : 0 ≤ E := sum_nonneg fun _ _ => mag_nonneg _
    have hl := C.local_energy x (s t) (s t) (C.mem x s t) (m t)
    rw [step_actual,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at hl
    let f := C.output x s - C.advanceOut x s m
    have h : power (t+1) f + dot u u ≤ E^2 := by
      have hh : power (t+1) f = power t f + f t ^ 2 := sum_range_succ _ _
      rw [hh,add_assoc]
      exact (congrArg (power t f + ·) hl).le.trans ih
    have hu : mag u ≤ E := by
      have hp : 0 ≤ power (t+1) f := sum_nonneg fun _ _ => sq_nonneg _
      apply le_of_sq_le_sq _ hE
      rw [mag_sq];linarith
    have eq : C.mem x s (t+1) - m (t+1) = u + e := by
      unfold u e advanceErr
      abel
    rw [eq,sum_range_succ]
    have hn := pow_le_pow_left₀ (mag_nonneg _) (mag_triangle u e) 2
    rw [mag_sq] at hn
    change power (t+1) f + dot (u+e) (u+e) ≤ (E + mag e)^2
    nlinarith only [hn,h,mag_sq u,mul_le_mul_of_nonneg_right hu (mag_nonneg e)]

theorem perturb_bound (x : X) (s b : Signal) (m : ℕ → Vec C.Mem) (hm : m 0 = 0) (T : ℕ) :
    size T (C.output x s - b) ≤
      (∑ i ∈ range T,mag (C.advanceErr x s m i)) + size T (C.advanceOut x s m - b) := by
  refine (size_triangle _ _ _).trans (add_le_add_left ?_ _)
  apply le_of_sq_le_sq _ (sum_nonneg fun _ _ => mag_nonneg _)
  rw [size_sq]
  exact (le_add_of_nonneg_right (dot_nonneg _)).trans (C.perturb_energy x s m hm T)

end DirectProduct.Clock
