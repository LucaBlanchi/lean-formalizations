module

public import Proofs.TreeDetect

@[expose] public noncomputable section

namespace Cheeger.Speed.Mini
open Classical Finset Street

/-- Only two of twelve edges can stay on the prescribed segment.
Away from it at most one edge can enter. The weight records this
difference in the moment bound. -/
def tilt (w : List Color) (p : X) : ℝ := if axis w p then 5 else 1

lemma tilt_bounds (w p) : 1 ≤ tilt w p ∧ tilt w p ≤ 5 := by
  unfold tilt; split <;> norm_num

lemma edge_card : Fintype.card Edge = 12 := by decide
lemma letter_card : Fintype.card Letter = 13 := by decide

lemma tilt_step (w : List Color) (p : X) :
    (Trial.uniform Letter).avg (fun a => (10:ℝ)^hit w p a * tilt w (p*step a))
      ≤ (23/13)*tilt w p := by
  let c : ℝ := if axis w p then 49 else 4
  have eq (i : Edge) : (10:ℝ)^hit w p (some i) * tilt w (p*step (some i)) =
      1 + if axis w (p*unit i) then c else 0 := by
    unfold c
    by_cases h : axis w p <;> by_cases q : axis w (p*unit i) <;> norm_num [hit,tilt,step,h,q]
  rw [Trial.avg_uniform,Fintype.sum_option,letter_card]
  simp only [eq]
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,card_univ,
    edge_card,Nat.cast_ofNat,mul_one,hit,step,pow_zero,one_mul]
  change (tilt w p + (12 + (neighbors w p).card*c))/13 ≤ _
  have bound := neighbor_count w p
  by_cases a : axis w p
  · rw [ite_eq_left a] at bound
    simp only [tilt,c,ite_eq_left a]
    linarith [(show ((neighbors w p).card:ℝ) ≤ 2 by exact_mod_cast bound)]
  rw [ite_eq_right a] at bound
  simp only [tilt,c,ite_eq_right a]
  linarith [(show ((neighbors w p).card:ℝ) ≤ 1 by exact_mod_cast bound)]

lemma mgf (w : List Color) (p : X) (k : ℕ) :
    (words Letter k).avg (fun u => (10:ℝ)^count w p u) ≤ tilt w p * (23/13)^k := by
  induction k generalizing p with
  | zero => simpa [words,count] using (tilt_bounds w p).1
  | succ k ih =>
    rw [Trial.runs_succ]
    simp only [count,pow_add,Trial.avg_mul]
    refine (Trial.mono _ (fun i => mul_le_mul_of_nonneg_left (ih (p*step i))
      (show 0 ≤ (10:ℝ)^hit w p i by positivity))).trans ?_
    simp only [← mul_assoc,Trial.avg_mul']
    exact (mul_le_mul_of_nonneg_right (tilt_step w p) (by positivity : 0 ≤ (23/13:ℝ)^k)).trans_eq
      (by rw [pow_succ]; ring)

/-- A union bound over the first contact time. Before that contact
no step contributes to the count. -/
def budget (w : List Color) : List Letter → ℝ
  | [] => 1
  | i::u => budget w u + 10*∑ p ∈ segment w, (10:ℝ)^count w (p*step i) u

lemma budget_le (w u p) : (10:ℝ)^count w p u ≤ budget w u := by
  induction u generalizing p with
  | nil => simp [count,budget]
  | cons i u ih =>
    rw [count,pow_add,budget]
    by_cases h : hit w p i = 0
    · rw [h,pow_zero,one_mul]
      exact (ih _).trans (le_add_of_nonneg_right (by positivity))
    have q : hit w p i = 1 ∧ axis w p := by
      cases i with
      | none => exact (h rfl).elim
      | some i =>
        simp only [hit] at h ⊢
        split at h
        next a => exact ⟨by rw [ite_eq_left a],a.1⟩
        contradiction
    rw [q.1,pow_one]
    have pos := (show 0 ≤ (10:ℝ)^count w p u by positivity).trans (ih p)
    exact le_add_of_nonneg_of_le pos (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun z => (10:ℝ)^count w (z*step i) u)
        (fun _ _ => by positivity) (segment_mem q.2)) (by norm_num))

lemma budget_avg (w : List Color) (k : ℕ) :
    (words Letter k).avg (budget w) ≤ (1+50*(w.length+1:ℝ)*k)*(23/13)^k := by
  induction k with
  | zero => simp [words,budget]
  | succ k ih =>
    rw [Trial.runs_succ]
    simp only [budget,Trial.avg_add,Trial.avg_const,Trial.avg_mul,Trial.avg_sum]
    have bound (i : Letter) :
        (∑ p ∈ segment w,
          (words Letter k).avg (fun u => (10:ℝ)^count w (p*step i) u)) ≤
          (w.length+1:ℝ)*(5*(23/13)^k) := by
      refine (sum_le_sum (fun p (_ : p ∈ segment w) =>
        (mgf w (p*step i) k).trans (mul_le_mul_of_nonneg_right (tilt_bounds ..).2
          (by positivity)))).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast segment_card w) (by positivity)
    have e := ((Trial.uniform Letter).all_of_forall (fun _ => True.intro)).upper
      (fun i _ => bound i)
    rw [← Trial.avg_sum (Trial.uniform Letter)]
    refine (add_le_add ih (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 10))).trans ?_
    rw [pow_succ,Nat.cast_succ]
    have p : 0 ≤ (1+50*(w.length+1:ℝ)*(k+1:ℝ))*(23/13)^k := by positivity
    linarith

end Cheeger.Speed.Mini
