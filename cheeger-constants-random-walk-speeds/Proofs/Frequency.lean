module

public import Proofs.Visits

@[expose] public noncomputable section

namespace Cheeger.Speed.Route
open Classical Finset Street

variable {ι H : Type} [Group H] (b : ι → H)
variable [Fintype ι] [Nonempty ι] (α : Type) [Fintype α] [Nonempty α]

def over (k j : ℕ) : ℝ := if k ≤ j then 1 else 0
lemma wait_nonneg (n k x) : 0 ≤ dwell b α n x (over k) :=
  (Trial.runs_length ..).lower fun s _ => by unfold over; split <;> norm_num

lemma wait_zero (n x) : dwell b α n x (over 0) = 1 := by simp [dwell,over]

lemma wait_succ (n k x) :
    dwell b α (n+1) x (over (k+1)) =
      lazy α ι * dwell b α n x (over (if x = 1 then k else k+1)) +
      (1-lazy α ι)*(Trial.uniform ι).avg (fun i => dwell b α n (x*b i) (over (k+1))) := by
  unfold dwell
  rw [plan_succ]
  by_cases e : x = 1
  · simp [holds,over,e,add_comm 1]
  simp [holds,over,e]

lemma wait_lower (n k : ℕ) (h : k ≤ n) :
    (lazy α ι)^k ≤ dwell b α n 1 (over k) := by
  induction k generalizing n with
  | zero => rw [pow_zero,wait_zero]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [wait_succ,ite_eq_left rfl,pow_succ']
      refine (mul_le_mul_of_nonneg_left (ih n (by omega)) lazy_pos.le).trans ?_
      refine le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr lazy_lt.le) ?_)
      exact ((Trial.uniform ι).all_of_forall (fun _ => True.intro)).lower
        (fun _ _ => wait_nonneg ..)

lemma wait_ratio (small : ∀ n, lazy α ι * green (plan α ι) (jump b) n 1 ≤ 1/4)
    (n k : ℕ) (x : H) (h : k = 0 → x = 1) :
    dwell b α n x (over (k+1)) ≤ 1/4 * dwell b α n x (over k) := by
  induction n generalizing k x with
  | zero =>
    simp [dwell,holds,over]
    split <;> norm_num
  | succ n ih =>
    cases k with
    | zero =>
      rw [h rfl,wait_zero,mul_one]
      refine le_trans ?_ (small (n+1))
      rw [← dwell_linear]
      refine Trial.mono _ fun s => ?_
      unfold over
      split
      next h => exact_mod_cast h
      positivity
    | succ k =>
      rw [wait_succ,wait_succ b α n k,mul_add,mul_left_comm (1/4),mul_left_comm (1/4)]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ lazy_pos.le)
        (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr lazy_lt.le))
      · split
        next e => exact ih k x (fun _ => e)
        exact ih (k+1) x (by omega)
      rw [← Trial.avg_mul]
      exact Trial.mono _ fun i => ih (k+1) _ (by omega)

lemma increment (small : ∀ n, lazy α ι * green (plan α ι) (jump b) n 1 ≤ 1/4)
    (n k : ℕ) :
    1/2 * dwell b α n 1 (over k) ≤ dwell b α n 1
      (fun j => (if j+1 = k+1 then (1:ℝ) else 0) - (if j = k+1 then (1:ℝ) else 0)) := by
  have eq (j : ℕ) :
      (if j+1 = k+1 then (1:ℝ) else 0) - (if j = k+1 then (1:ℝ) else 0) =
        over k j - 2*over (k+1) j + over (k+2) j := by
    unfold over
    split_ifs <;> first | norm_num1; done | omega
  have d : dwell b α n 1
      (fun j => (if j+1 = k+1 then (1:ℝ) else 0) - (if j = k+1 then (1:ℝ) else 0)) =
      dwell b α n 1 (over k) - 2*dwell b α n 1 (over (k+1)) + dwell b α n 1 (over (k+2)) := by
    simp only [dwell,eq,Trial.avg_add,Trial.avg_sub,Trial.avg_mul]
  rw [d]
  linarith [wait_ratio b α small n k 1 (fun _ => rfl),wait_nonneg b α n (k+2) 1]

lemma exact_lower (small : ∀ n, lazy α ι * green (plan α ι) (jump b) n 1 ≤ 1/4)
    (n k : ℕ) (x : H) :
    (1/2)*(lazy α ι)^(k+1)*(n-k:ℝ) ≤
      ((plan α ι).runs n).avg (fun s => exactSites b x s (k+1)) := by
  let F (j : ℕ) : ℝ := if j = k+1 then 1 else 0
  change _ ≤ ((plan α ι).runs n).avg (fun s => total b x s F)
  have f0 : F 0 = 0 := by simp [F]
  have p := lazy_pos (α := α) (ι := ι)
  induction n generalizing x with
  | zero =>
    simp [total,foot,holds,f0]; positivity
  | succ n ih =>
    rw [total_succ b α n x f0,Nat.cast_succ]
    have av := ((plan α ι).all_of_forall (fun _ => True.intro)).lower
      (fun i _ => ih (x*jump b i))
    have step := mul_le_mul_of_nonneg_left (increment b α small n k) p.le
    by_cases h : k ≤ n
    · have h' := mul_le_mul_of_nonneg_left (wait_lower b α n k h) p.le
      unfold F
      rw [pow_succ'] at av ⊢
      linarith
    have non := ((plan α ι).all_of_forall (fun _ => True.intro)).lower (fun i _ =>
      ((plan α ι).runs_length n).lower (f := fun s => total b (x*jump b i) s F)
        (c := 0) (fun s _ => sum_nonneg fun _ _ => by unfold F; split <;> norm_num))
    refine le_trans (b := 0) ?_ (add_nonneg ?_ non)
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (by exact_mod_cast (show n+1 ≤ k by omega)))
    exact (mul_nonneg p.le (mul_nonneg (by norm_num) (wait_nonneg b α n k 1))).trans step

end Cheeger.Speed.Route
