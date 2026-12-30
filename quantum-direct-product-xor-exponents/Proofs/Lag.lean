module

public import Proofs.OptimalClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Linearity and causality turn a delayed step response into a delay on every signal. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers
open scoped Classical
variable {X A : Type} {enc : X → Cube A} {F d : Vec X} {q : ℕ}

namespace Timed
variable (C : Timed enc F d) (x : X)

theorem additive (s u : Signal) :
    C.output x (s+u) = C.output x s + C.output x u := by
  have e (a b : ℝ) (v w : Vec C.Mem) :
      C.step x (a+b) (v+w) = C.step x a v + C.step x b w := by
    rw [C.realization,C.realization,C.realization]
    exact map_add (C.S x).act (a,v) (b,w)
  have h (t) : C.mem x (s+u) t = C.mem x s t + C.mem x u t := by
    induction t with
    | zero => simp [mem]
    | succ t ih => rw [mem,mem,mem,ih,Pi.add_apply,e];rfl
  ext i
  simp only [output,h,Pi.add_apply,e,Prod.fst_add]

def lag (s : Signal) : Signal
  | 0 => 0
  | t+1 => s t

theorem delayed (s : Signal) :
    C.output x (lag s) = lag (C.output x s) := by
  have h₀ : C.step x 0 0 = 0 := by rw [C.realization];exact map_zero _
  have h (t) : C.mem x (lag s) (t+1) = C.mem x s t := by
    induction t with
    | zero => simp [mem,lag,h₀]
    | succ t ih => rw [mem,lag,ih];rfl
  ext i
  cases i with
  | zero => simp [output,mem,lag,h₀]
  | succ i => rw [output,h,lag];rfl

theorem pure_delay (he : ∀ t,C.output x 1 t = if q ≤ t then F x else 0)
    (s : Signal) (t : ℕ) :
    C.output x s t = if q ≤ t then F x * s (t-q) else 0 := by
  induction t generalizing s with
  | zero =>
    have h : C.output x s 0 = C.output x (s 0 • (1:Signal)) 0 := by simp [output,mem]
    rw [h,C.homogeneous,Pi.smul_apply,smul_eq_mul,he]
    split <;>simp [mul_comm]
  | succ t ih =>
    let u : Signal := fun i => s (i+1)-s 0
    have e : s = s 0 • (1:Signal) + lag u := by ext i;cases i <;>simp [lag,u]
    conv => lhs;rw [e,C.additive,C.delayed,C.homogeneous,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,he,lag,ih]
    by_cases h : q ≤ t
    · simp [h,show q ≤ t+1 by omega,show t+1-q=t-q+1 by omega,u];ring
    by_cases h' : q=t+1
    · simp [h',mul_comm]
    simp [h,show ¬ q ≤ t+1 by omega]

def cheap (q : ℕ) := (q:ℝ)⁻¹ * C.early x q

theorem cheap_nonneg (hf : F x*F x=1) (hd : d x ≤ q) :
    0 ≤ F x * C.cheap x q := by
  unfold cheap
  rw [mul_left_comm]
  exact mul_nonneg (by positivity) (by linarith [C.early_ge x hf q])

theorem cheap_pos (hf : F x*F x=1) (hd : d x < q) (hq : 0 < q) :
    0 < F x * C.cheap x q := by
  unfold cheap
  rw [mul_left_comm]
  exact mul_pos (by positivity) (by linarith [C.early_ge x hf q])

theorem cheap_zero (hf : F x*F x=1) (hd : d x ≤ q) (hq : 0 < q)
    (hz : F x * C.cheap x q = 0) :
    d x = q ∧ ∀ s t,C.output x s t = if q ≤ t then F x * s (t-q) else 0 := by
  have he : C.early x q = 0 := by
    unfold cheap at hz
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by intro h;rw [h] at hf;norm_num at hf))).resolve_left (by positivity)
  obtain ⟨hd',he'⟩ := C.early_zero x hf hd he
  exact ⟨hd',C.pure_delay x he'⟩

theorem cheap_transition [Fintype X] (hq : 0 < q) :
    Transition enc 1 (q-1) (fun w => C.cheap (w 0) q) := by
  let c := (Real.sqrt q)⁻¹
  have hc : c*c = (q:ℝ)⁻¹ := by
    unfold c
    rw [←mul_inv,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have he : c*c*power q 1 = 1 := by simp [hc,power,ne_of_gt hq]
  have hb : dot (c • samples q 1) (c • samples q 1) = 1 := by
    rw [dot_scale,scale_right,←mul_assoc,samples_power,he]
  have h := transition (C.chain 1) he _ hb
  convert h using 1
  funext w
  rw [dot_scale,←mul_assoc,hc,chain_step]
  unfold cheap early
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [dot,samples,Pi.one_apply,one_mul]
  rfl

end Timed
end DirectProduct.Clock
