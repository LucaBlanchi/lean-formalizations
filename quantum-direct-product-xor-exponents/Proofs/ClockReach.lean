module

public import Proofs.Clock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite truncation of the clock gives an actual transition amplitude. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers
open scoped Classical
variable {X A : Type} [Fintype X] {enc : X → Cube A} (C : Clock enc)
  {T t n : ℕ} {s : Signal} {c : ℝ}

def buffer (T t : ℕ) (s : Signal) (x : X) : Vec (Fin T) :=
  fun i => if i.val < t then C.output x s i else s i

def snapshot (T t : ℕ) (s : Signal) (x : X) : Vec (Fin T ⊕ C.Mem) :=
  Sum.elim (C.buffer T t s x) (C.mem x s t)

omit [Fintype X] in
theorem buffer_next (ht : t < T) (x y : X) :
    dot (C.buffer T (t+1) s x) (C.buffer T (t+1) s y) - dot (C.buffer T t s x) (C.buffer T t s y) =
      C.output x s t*C.output y s t - s t*s t := by
  unfold dot
  rw [←sum_sub_distrib,sum_eq_single (⟨t,ht⟩ : Fin T)]
  · simp [buffer]
  · intro i _ h
    have e : i.val ≠ t := fun he => h (Fin.ext he)
    simp [buffer,show i.val < t+1 ↔ i.val < t by omega]
  simp

def routed (T t : ℕ) : Fin T ⊕ C.Mem → Option A :=
  Sum.elim (fun _ => none) (fun i => if t=0 then none else C.j i)

omit [Fintype X] in
theorem query_snapshot (T t : ℕ) (x : X) :
    phaseMem (C.routed T t) (enc x) (C.snapshot T t s x) =
      Sum.elim (C.buffer T t s x) (phaseMem C.j (enc x) (C.mem x s t)) := by
  ext i
  cases i with
  | inl i => exact one_mul _
  | inr i =>
    by_cases h : t=0
    · simp [phaseMem,snapshot,h,mem]
    simp [phaseMem,routed,snapshot,h]

omit [Fintype X] in
theorem energy_snapshot (ht : t < T) (x y : X) :
    dot (phaseMem (C.routed T t) (enc x) (C.snapshot T t s x))
      (phaseMem (C.routed T t) (enc y) (C.snapshot T t s y)) =
    dot (C.snapshot T (t+1) s x) (C.snapshot T (t+1) s y) := by
  rw [query_snapshot,query_snapshot,dot_join,snapshot,snapshot,dot_join]
  have h := C.energy x y (s t) (s t) (C.mem x s t) (C.mem y s t)
  rw [step_actual,step_actual] at h
  dsimp only at h
  linarith only [h,C.buffer_next (s:=s) ht x y]

def samples (T : ℕ) (s : Signal) : Vec (Fin T) := fun i => s i

theorem samples_power (T : ℕ) (s : Signal) :
    dot (samples T s) (samples T s) = power T s := by
  simp only [power,dot,samples,← Fin.sum_univ_eq_sum_range,sq]

theorem snapshot_run (ht : t ≤ T) (hc : c*c*power T s = 1) :
    ∃ v, Pure A (Fin T ⊕ C.Mem) (t-1) v ∧ ∀ x,v (enc x) = c • C.snapshot T t s x := by
  induction t with
  | zero =>
    let u := Sum.elim (samples T s) (0 : Vec C.Mem)
    have hu : dot (c • u) (c • u) = 1 := by
      rw [dot_scale,scale_right,←mul_assoc]
      simp only [u,dot_join,samples_power,dot_zero,add_zero,hc]
    refine ⟨_,.start _ hu,fun x => ?_⟩
    change c • u = _
    have e : C.buffer T 0 s x = samples T s := by ext; simp [buffer,samples]
    simp [u,snapshot,mem,e]
  | succ t ih =>
    obtain ⟨u,hu,he⟩ := ih (by omega)
    let a := fun x => phaseMem (C.routed T t) x (u x)
    have ha : Pure A (Fin T ⊕ C.Mem) t a := by
      by_cases h : t=0
      · subst t
        have eq : a = u := by
          ext x i
          cases i <;> simp [a,routed,phaseMem,phase]
        rw [eq];exact hu
      rw [show t = t-1+1 by omega]
      exact hu.query (C.routed T t)
    obtain ⟨G,hG⟩ := align (fun x => a (enc x)) (fun x => c • C.snapshot T (t+1) s x) (by
      ext x y
      have ha' (x : X) : a (enc x) =
          c • phaseMem (C.routed T t) (enc x) (C.snapshot T t s x) := by
        ext i
        simp [a,he,phaseMem,mul_left_comm]
      rw [gram,gram,ha',ha',dot_scale,scale_right,C.energy_snapshot ht,dot_scale,scale_right])
    exact ⟨_,ha.free G,hG⟩

theorem transition (D : Clock (codes enc n)) (hc : c*c*power T s = 1)
    (b : Vec (Fin T)) (hb : dot b b = 1) :
    Transition enc n (T-1) (fun x => c * dot b (samples T (D.output x s))) := by
  obtain ⟨v,hv,he⟩ := D.snapshot_run le_rfl hc
  refine ⟨_,inferInstance,v,Sum.elim b 0,hv,?_,fun x => ?_⟩
  · rw [dot_join,hb,dot_zero,add_zero]
  change _ = dot (Sum.elim b 0) (v (codes enc n x))
  rw [he,scale_right,snapshot,dot_join,zero_dot,add_zero]
  have e : D.buffer T T s x = samples T (D.output x s) := by
    ext i
    simp [buffer,samples,i.isLt]
  rw [e]

end DirectProduct.Clock
