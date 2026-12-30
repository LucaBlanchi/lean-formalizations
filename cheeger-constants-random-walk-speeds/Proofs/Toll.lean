module

public import Proofs.Street

@[expose] public noncomputable section

namespace Cheeger.Speed.Street
open Finset Classical

/-- Each edge between x and the indicated positive translate contributes
0,1,2 or 3. Crossing costs one except for a matching label, which costs three. -/
def cell (x : P) (w : List Color) (p : P) (i : ℤ) : ℤ :=
  if ht p ≤ i then if tag p i = tag x i then 0 else 2
  else if tag p i = tag (x * key w) i then 3 else 1

def segment (x : P) (w : List Color) := Ico (ht x) (ht x + w.length)

def toll (x : P) (w : List Color) (p : P) : ℤ :=
  ∑ i ∈ segment x w, cell x w p i

lemma segment_size (x w) : (segment x w).card = w.length := by
  simp [segment,Int.card_Ico]

lemma toll_range (x w p) : 0 ≤ toll x w p ∧ toll x w p ≤ 3*(w.length : ℤ) := by
  constructor
  · apply sum_nonneg; intro i _; unfold cell; split_ifs <;> decide
  calc
    _ ≤ ∑ _ ∈ segment x w, (3:ℤ) := sum_le_sum (fun i _ => by unfold cell; split_ifs <;> decide)
    _ = _ := by simp [segment_size,mul_comm]

@[simp] lemma toll_base (x w) : toll x w x = 0 := by
  apply sum_eq_zero
  intro i hi
  simp [cell,(mem_Ico.mp hi).1]

@[simp] lemma toll_end (x w) : toll x w (x*key w) = 3*(w.length : ℤ) := by
  have eq (i) (hi : i ∈ segment x w) : cell x w (x*key w) i = 3 := by
    simp [cell,(mem_Ico.mp hi).2.not_ge]
  simp [toll,sum_congr rfl eq,segment_size,mul_comm]

lemma toll_up (x w p a) :
    |toll x w (p*hop a) - toll x w p| ≤ 1 + 2*(hit (ht x) w p (some (true,a)) : ℤ) := by
  have same (i) (e : i ≠ ht p) : cell x w (p*hop a) i = cell x w p i := by
    simp only [cell,ht_mul,ht_hop,tag_mul p,tag_hop,sub_eq_zero,ite_eq_right e,add_zero,
      show ht p + 1 ≤ i ↔ ht p ≤ i by omega]
  by_cases h : ht p ∈ segment x w
  · unfold toll
    rw [← sum_erase_add _ _ h,← sum_erase_add (segment x w) (cell x w p) h,
      sum_congr (s₂ := (segment x w).erase (ht p)) rfl (fun i hi => same i (mem_erase.mp hi).1)]
    rw [add_sub_add_left_eq_sub]
    simp only [cell,ht_mul,ht_hop,tag_mul p,tag_hop,sub_self,ite_true,le_refl,
      ite_eq_right (show ¬ ht p+1 ≤ ht p by omega),hit]
    split_ifs with h₁ h₂ h₃ <;> first | decide | skip
    exfalso
    rw [tag_mul,h₂] at h₁
    exact h₃ (add_left_cancel h₁)
  have eq : toll x w (p*hop a) = toll x w p := by
    apply sum_congr rfl
    intro i hi
    exact same i (by rintro rfl; contradiction)
  rw [eq,sub_self,abs_zero]
  omega

lemma toll_step (x w p a) :
    |toll x w (p*move a) - toll x w p| ≤ 1 + 2*(hit (ht x) w p a : ℤ) := by
  rcases a with _|⟨(_|_),a⟩
  · simp [move,hit]
  · have t := toll_up x w (p*(hop a)⁻¹) a
    rw [mul_assoc,inv_mul_cancel,mul_one,abs_sub_comm] at t
    simpa [move,hit,sub_eq_add_neg] using t
  exact toll_up x w p a

lemma ht_step (p a) : |ht (p*move a) - ht p| ≤ 1 := by
  rcases a with _|⟨(_|_),a⟩ <;> simp [move]

lemma ht_word (p u) : |ht (p*val move u) - ht p| ≤ (u.length : ℤ) := by
  induction u generalizing p with
  | nil => simp
  | cons a u ih =>
    rw [val_cons,← mul_assoc,List.length_cons,Nat.cast_succ]
    exact (abs_sub_le _ (ht (p*move a)) _).trans (add_le_add (ih _) (ht_step p a))

end Cheeger.Speed.Street
