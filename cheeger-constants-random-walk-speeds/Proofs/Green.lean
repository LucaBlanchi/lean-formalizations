module

public import Proofs.Returns

@[expose] public noncomputable section

namespace Cheeger.Speed.Route
open Classical Finset Street Multiplicative

variable {α ι H : Type} [Group H]

/-- Partial Green function. Only finite sums are needed. -/
def green (t : Trial ι) (b : ι → H) (n : ℕ) (x : H) :=
  ∑ i ∈ range n, ret t b i x

@[simp] lemma green_zero (t : Trial ι) (b : ι → H) (x : H) : green t b 0 x = 0 := by
  simp [green]

lemma green_last (t : Trial ι) (b : ι → H) (n : ℕ) (x : H) :
    green t b (n+1) x = green t b n x + ret t b n x := sum_range_succ ..

lemma green_succ (t : Trial ι) (b : ι → H) (n : ℕ) (x : H) :
    green t b (n+1) x = (if x = 1 then 1 else 0) +
      t.avg (fun i => green t b n (x*b i)) := by
  unfold green
  rw [sum_range_succ',add_comm,ret_zero,Trial.avg_sum]
  simp only [ret_succ]

variable [Fintype α] [Nonempty α] [Fintype ι] [Nonempty ι]
lemma lazy_pos : 0 < lazy α ι := by
  unfold lazy
  positivity

omit [Nonempty α] in
lemma lazy_lt : lazy α ι < 1 := by
  unfold lazy
  rw [div_lt_one (by positivity),degree]
  have := Fintype.card_pos (α := ι)
  exact_mod_cast Nat.lt_add_of_pos_right (by omega : 0 < 4*Fintype.card ι)

lemma green_lazy (α : Type) [Fintype α] [Nonempty α] (b : ι → H) (n : ℕ) (x : H) :
    (1-lazy α ι) * green (plan α ι) (jump b) n x ≤ green (Trial.uniform ι) b n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [green_succ,plan_avg,jump_none,mul_one,green_succ]
    have hp := lazy_pos (α := α) (ι := ι)
    have hq := lazy_lt (α := α) (ι := ι)
    have u := ih x
    have v := Trial.mono (Trial.uniform ι) (fun i => ih (x*b i))
    rw [Trial.avg_mul] at v
    have t : green (Trial.uniform ι) b n x ≤
        (if x = 1 then 1 else 0) + (Trial.uniform ι).avg (fun i => green (Trial.uniform ι) b n (x*b i)) := by
      rw [← green_succ,green_last]; exact le_add_of_nonneg_right (ret_nonneg ..)
    simp only [jump_some]
    linarith [mul_le_mul_of_nonneg_left (u.trans t) hp.le,
      mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hq.le)]

variable (m : ℕ) [NeZero m]
abbrev Grid (m : ℕ) := Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ ×
  Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ × Multiplicative (ZMod m)
abbrev Dir (m : ℕ) := Bool × Bool × Bool × Bool × Bool × Bool × Multiplicative (ZMod m)

def grid : Dir m → Grid m := both sign (both sign (both sign (both sign (both sign (both sign id)))))

lemma dirs : Fintype.card (Dir m) = 64*m := by
  simp [Dir,ZMod.card]; ring

lemma ret_cyclic (n : ℕ) :
    ret (Trial.uniform (Multiplicative (ZMod m))) id (n+1) 1 = 1/(m:ℝ) := by
  rw [ret,Trial.runs_succ,Trial.interchange]
  have eq (w : List (Multiplicative (ZMod m))) :
      (Trial.uniform _).avg (fun a =>
        if 1*val id (a::w) = 1 then (1:ℝ) else 0) = 1/(m:ℝ) := by
    simp [Trial.avg_uniform,mul_eq_one_iff_eq_inv,ZMod.card]
  refine (Trial.congr _ ?_).trans (Trial.avg_const ..)
  intro w
  convert eq w using 2
  funext a
  split <;> simp_all

lemma grid_ret (n : ℕ) :
    ret (Trial.uniform _) (grid m) (n+1) 1 ≤
      1/(m:ℝ)*(1/(n+1:ℝ) - 1/(n+2:ℝ)) := by
  let p := ret (Trial.uniform _) sign (n+1) 1
  have hp := sign_bound (n+1)
  have ps : p^2 ≤ 1/(n+2:ℝ) := by
    push_cast at hp
    convert hp using 2; ring
  have eq : ret (Trial.uniform _) (grid m) (n+1) 1 = 1/(m:ℝ)*(p^2)^3 := by
    unfold grid p
    simp only [show (1 : Grid m) = (1,1,1,1,1,1,1) from rfl,ret_both,ret_cyclic]
    ring
  rw [eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pow_le_pow_left₀ (sq_nonneg _) ps 3).trans ?_
  have h : (0:ℝ) < n+1 := by positivity
  have i : (0:ℝ) < n+2 := by positivity
  field_simp
  nlinarith

lemma grid_sum (n : ℕ) : green (Trial.uniform _) (grid m) n 1 ≤ 1+1/(m:ℝ) := by
  cases n with
  | zero => rw [green_zero]; positivity
  | succ n =>
    unfold green
    rw [sum_range_succ',ret_zero,ite_eq_left rfl,add_comm]
    refine add_le_add le_rfl ((sum_le_sum (fun j (_ : j ∈ range n) => grid_ret m j)).trans ?_)
    rw [← mul_sum]
    have e (i : ℕ) : (i+2:ℝ) = ((i+1:ℕ):ℝ)+1 := by push_cast; ring
    simp only [e]
    rw [sum_range_sub' (fun i => 1/(i+1:ℝ))]
    simp only [Nat.cast_zero,zero_add,div_one]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

end Cheeger.Speed.Route
