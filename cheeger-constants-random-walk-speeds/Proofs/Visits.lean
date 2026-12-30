module

public import Proofs.Green

@[expose] public noncomputable section

namespace Cheeger.Speed.Route
open Classical Finset Street

variable {α ι H : Type} [Group H] (b : ι → H)

lemma holds_shift (x y z : H) (s : List (Option ι)) :
    holds b (z*y) (z*x) s = holds b y x s := by
  induction s generalizing x with
  | nil => rfl
  | cons j s ih =>
    cases j <;> simp [holds,mul_assoc,ih]

lemma holds_self (x : H) (s : List (Option ι)) :
    holds b x x s = holds b 1 1 s := by simpa using holds_shift b 1 1 x s

lemma holds_absent {y x : H} {s : List (Option ι)} (hy : y ∉ foot b x s) :
    holds b y x s = 0 := by
  induction s generalizing x with
  | nil => rfl
  | cons j s ih =>
    cases j with
    | none =>
      rw [foot_none] at hy
      have ne : x ≠ y := by rintro rfl; exact hy (start_mem ..)
      simp [holds,ne,ih hy]
    | some i =>
      rw [foot,jump_some] at hy
      exact ih (fun h => hy (mem_insert_of_mem h))

def total (x : H) (s : List (Option ι)) (F : ℕ → ℝ) :=
  ∑ y ∈ foot b x s, F (holds b y x s)

lemma total_move (x i s) {F : ℕ → ℝ} (f0 : F 0 = 0) :
    total b x (some i::s) F = total b (x*b i) s F := by
  unfold total
  rw [foot,jump_some]
  simp only [holds]
  by_cases e : x ∈ foot b (x*b i) s
  · rw [insert_eq_of_mem e]
  rw [sum_insert e,holds_absent b e,f0,zero_add]

lemma total_hold (x s F) :
    total b x (none::s) F = total b x s F +
      (F (holds b 1 1 s + 1) - F (holds b 1 1 s)) := by
  unfold total
  rw [foot_none]
  have eq (z : H) : F (holds b z x (none::s)) = F (holds b z x s) +
      (if z = x then F (holds b 1 1 s + 1) - F (holds b 1 1 s) else 0) := by
    by_cases h : z = x
    · subst z; simp [holds,holds_self,add_comm]
    simp [holds,h,Ne.symm h]
  simp only [eq,sum_add_distrib,sum_ite_eq',ite_eq_left (start_mem b x s)]

variable [Fintype α] [Nonempty α] [Fintype ι] [Nonempty ι]
variable (α : Type) [Fintype α] [Nonempty α]

lemma plan_succ (n : ℕ) (f : List (Option ι) → ℝ) :
    ((plan α ι).runs (n+1)).avg f =
      lazy α ι * ((plan α ι).runs n).avg (fun s => f (none::s)) +
      (1-lazy α ι)*(Trial.uniform ι).avg (fun i =>
        ((plan α ι).runs n).avg (fun s => f (some i::s))) := by
  rw [Trial.runs_succ,plan_avg]

def dwell (α : Type) [Fintype α] [Nonempty α] (n : ℕ) (x : H) (F : ℕ → ℝ) :=
  ((plan α ι).runs n).avg (fun s => F (holds b 1 x s))

lemma dwell_succ (n : ℕ) (x : H) (F : ℕ → ℝ) :
    dwell b α (n+1) x F =
      (if x = 1 then lazy α ι * dwell b α n 1 (fun k => F (k+1)-F k) else 0) +
      (plan α ι).avg (fun i => dwell b α n (x*jump b i) F) := by
  unfold dwell
  rw [plan_succ,plan_avg]
  simp only [jump_none,jump_some,mul_one,holds]
  by_cases h : x = 1
  · subst x
    simp only [ite_true,add_comm 1,Trial.avg_sub]
    ring
  simp [h]

lemma dwell_linear (n : ℕ) (x : H) :
    dwell b α n x Nat.cast = lazy α ι * green (plan α ι) (jump b) n x := by
  induction n generalizing x with
  | zero => simp [dwell,holds]
  | succ n ih =>
    rw [dwell_succ,green_succ]
    have eq : dwell b α n 1 (fun k => ((k+1:ℕ):ℝ)-k) = 1 := by simp [dwell]
    rw [eq]
    simp only [ih,Trial.avg_mul]
    split <;> ring

lemma dwell_exp {r B : ℝ} (hr : 1 ≤ r)
    (small : ∀ n, 1 + lazy α ι * (r-1) * B * green (plan α ι) (jump b) n 1 ≤ B)
    (n : ℕ) (x : H) :
    dwell b α n x (fun k => r^k) ≤
      1 + lazy α ι * (r-1) * B * green (plan α ι) (jump b) n x := by
  induction n generalizing x with
  | zero => simp [dwell,holds]
  | succ n ih =>
    rw [dwell_succ,green_succ]
    let t := plan α ι
    have d : dwell b α n 1 (fun k => r^(k+1) - r^k) ≤ (r-1)*B := by
      have e (k : ℕ) : r^(k+1) - r^k = (r-1)*r^k := by rw [pow_succ]; ring
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ((ih 1).trans (small n)) (sub_nonneg.mpr hr))
      unfold dwell
      simp only [e,Trial.avg_mul,le_refl]
    have av := t.mono (fun i => ih (x*jump b i))
    rw [Trial.avg_add,Trial.avg_const,Trial.avg_mul] at av
    unfold t at av
    split
    · linarith [mul_le_mul_of_nonneg_left d (lazy_pos (ι := ι) (α := α)).le]
    linarith

lemma total_succ (n : ℕ) (x : H) {F : ℕ → ℝ} (f0 : F 0 = 0) :
    ((plan α ι).runs (n+1)).avg (fun s => total b x s F) =
      lazy α ι * dwell b α n 1 (fun k => F (k+1)-F k) +
      (plan α ι).avg (fun i =>
        ((plan α ι).runs n).avg (fun s => total b (x*jump b i) s F)) := by
  rw [plan_succ,plan_avg]
  unfold dwell
  simp only [total_hold,total_move b _ _ _ f0,jump_none,jump_some,mul_one,Trial.avg_add]
  ring

lemma total_upper {F : ℕ → ℝ} (f0 : F 0 = 0) (C : ℝ)
    (bd : ∀ n, lazy α ι * dwell b α n 1 (fun k => F (k+1)-F k) ≤ C)
    (n : ℕ) (x : H) :
    ((plan α ι).runs n).avg (fun s => total b x s F) ≤ C*n := by
  induction n generalizing x with
  | zero => simp [total,foot,holds,f0]
  | succ n ih =>
    rw [total_succ b α n x f0,Nat.cast_succ]
    have e := ((plan α ι).all_of_forall (fun _ => True.intro)).upper
      (fun i _ => ih (x*jump b i))
    linarith [bd n]

lemma total_lower {F : ℕ → ℝ} (f0 : F 0 = 0) (C : ℝ)
    (bd : ∀ n, C ≤ lazy α ι * dwell b α n 1 (fun k => F (k+1)-F k))
    (n : ℕ) (x : H) :
    C*n ≤ ((plan α ι).runs n).avg (fun s => total b x s F) := by
  induction n generalizing x with
  | zero => simp [total,foot,holds,f0]
  | succ n ih =>
    rw [total_succ b α n x f0,Nat.cast_succ]
    have e := ((plan α ι).all_of_forall (fun _ => True.intro)).lower
      (fun i _ => ih (x*jump b i))
    linarith [bd n]

end Cheeger.Speed.Route
