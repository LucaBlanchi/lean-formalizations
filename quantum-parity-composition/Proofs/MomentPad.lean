module

public import Proofs.MomentFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A spare coordinate permits testing two endpoints of unequal norms,
including a zero initial vector. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Moment
open Finset
open scoped Classical
variable {A H : Type} [Fintype A] [Fintype H] {t : ℕ}

def pad (v : Vec H) (a : ℝ) : Vec (Option H)
  | none => a
  | some i => v i

theorem pad_inner (v u : Vec H) (a b : ℝ) :
    inner (pad v a) (pad u b) = a*b + inner v u := by
  simp [inner,pad,Fintype.sum_option]

def extra (D : Op H) : Op (Option H) where
  toFun := fun v => pad (D (fun i => v (some i))) (v none)
  map_add' v u := by
    have e : (fun i => (v+u) (some i)) = (fun i => v (some i)) + (fun i => u (some i)) := rfl
    rw [e,map_add]
    ext i;cases i <;>rfl
  map_smul' c v := by
    have e : (fun i => (c • v) (some i)) = c • (fun i => v (some i)) := rfl
    rw [e,map_smul]
    ext i;cases i <;>rfl

omit [Fintype A] in
theorem extra_le {D : Option A → Op H} (h : contractive D) :
    contractive (fun i => extra (D i)) := by
  intro i v
  let w : Vec H := fun j => v (some j)
  change inner (pad (D i w) (v none)) (pad (D i w) (v none)) ≤ _
  rw [pad_inner]
  exact (add_le_add_right (h i w) _).trans (by simp [inner,w,Fintype.sum_option])

omit [Fintype A] [Fintype H] in
theorem extra_run (D : Option A → Op H) (l : List (Option A)) (v : Vec H) (a : ℝ) :
    runWord (fun i => extra (D i)) l (pad v a) = pad (runWord D l v) a := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (extra (D i)) ih

theorem test {p μ : Vec (Cube A)} (h : fcbLE p t 1) {u v : Vec H} {D : Option A → Op H}
    (hc : contractive D)
    (ht : ∀ l : List (Option A), l.length=t → inner u (runWord D l v) = inner μ (word l))
    (he : inner μ p = inner u u) : inner u u ≤ inner v v := by
  by_contra! hlt
  let a := (inner u u - inner v v)/2
  have ha : 0 < a := by unfold a;linarith
  let b := √(inner u u / (a + inner v v))
  have hm := pos v
  have hu := hm.trans_lt hlt
  have hb : 1 < b := by
    have h' : 1 < inner u u / (a + inner v v) := by
      rw [lt_div_iff₀ (by positivity)]
      unfold a;linarith
    simpa [b] using Real.sqrt_lt_sqrt zero_le_one h'
  have hn : inner (b • pad v (√a)) (b • pad v (√a)) = inner u u := by
    rw [scale_left,scale_right,←mul_assoc,pad_inner,Real.mul_self_sqrt ha.le]
    unfold b
    rw [Real.mul_self_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  have hw (l : List (Option A)) (hl : l.length=t) :
      inner (pad u 0) (runWord (fun i => extra (D i)) l (b • pad v (√a))) =
        inner (b • μ) (word l) := by
    rw [←Probe.run_apply,map_smul,Probe.run_apply,extra_run,scale_right,pad_inner,zero_mul,zero_add,
      ht l hl,scale_left]
  have ht' := h _ _ (pad u 0) _ _ _ (extra_le hc)
    (by rw [hn,pad_inner,zero_mul,zero_add]) (by rw [hn];exact hu) hw
  rw [scale_left,he,hn,one_mul] at ht'
  exact (lt_mul_of_one_lt_left hu hb).not_ge ((le_abs_self _).trans ht')

end ParityComposition.Moment
