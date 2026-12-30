module

public import Proofs.Interval

@[expose] public noncomputable section

namespace Cheeger.Speed.Route
open Classical Finset Street Filter

variable {α ι H : Type} [Group H]

def unitBit (i : α) : α → Bit := fun j => if j = i then on else 1

lemma unit_frame : Frame (unitBit (α := α)) := by
  constructor
  · intro i j e
    by_contra ne
    have := congrFun e i
    simp [unitBit,ne,on_ne] at this
  · intro i
    refine ⟨i,eq_inv_of_mul_eq_one_right ?_⟩
    funext j
    by_cases h : j = i <;> simp [h,unitBit]
  intro i e
  have := congrFun e i
  simp [unitBit,on_ne] at this

variable [Fintype α]
def lit (f : α → Bit) := ∑ i, if f i = 1 then (0:ℝ) else 1
@[simp] lemma lit_one : lit (1 : α → Bit) = 0 := by simp [lit]

lemma lit_toggle (i : α) (f : α → Bit) :
    lit (unitBit i * f) = lit f + (1 - 2 * (if f i = 1 then 0 else 1)) := by
  have eq (j : α) :
      (if (unitBit i * f) j = 1 then (0:ℝ) else 1) =
        (if f j = 1 then 0 else 1) +
        (if j = i then (1-2*(if f i = 1 then 0 else 1)) else 0) := by
    by_cases e : j = i
    · subst j
      rcases bit (f i) with h|h <;> norm_num [unitBit,h,on_ne]
    simp [unitBit,e]
  simp only [lit,eq,sum_add_distrib,Fintype.sum_ite_eq']

lemma lit_le (i : α) (f : α → Bit) : lit (unitBit i * f) ≤ lit f + 1 := by
  rw [lit_toggle]
  split <;> linarith

lemma lit_length (u : List α) : lit (val unitBit u) ≤ u.length := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [val_cons,List.length_cons,Nat.cast_succ]
    exact (lit_le ..).trans (add_le_add_left ih _)

variable (b : ι → H)
lemma lit_total (u : List (Step α ι)) (x : H) (S : Finset H) :
    (∑ y ∈ S, lit (val unitBit (localWord b y x u))) ≤ u.length := by
  induction u generalizing x with
  | nil => simp [localWord]
  | cons i u ih =>
    rw [List.length_cons,Nat.cast_succ]
    cases i with
    | inr p =>
      simp only [localWord]
      exact (ih _).trans (le_add_of_nonneg_right (by norm_num))
    | inl a =>
      have step (y : H) :
          lit (val unitBit (localWord b y x (.inl a::u))) ≤
            lit (val unitBit (localWord b y x u)) + if y = x then 1 else 0 := by
        by_cases e : y = x
        · subst y; simpa [localWord] using lit_le a (val unitBit (localWord b x x u))
        simp [localWord,e,Ne.symm e]
      refine (sum_le_sum (fun y (_ : y ∈ S) => step y)).trans ?_
      rw [sum_add_distrib,sum_ite_eq']
      exact add_le_add (ih _) (by split <;> norm_num)

variable [Fintype ι]
lemma lit_size (u : List (Step α ι)) (S : Finset H) :
    (∑ y ∈ S, lit (val unitBit (localWord b y 1 u))) ≤ wordCost (act b unitBit) u := by
  obtain ⟨v,hv,h⟩ := shortest (act b unitBit) u
  have eq := ((same_iff ..).mp h).2.1
  simpa only [eq,hv,wordCost] using lit_total b v 1 S

variable [Nonempty α]
def credit (α : Type) [Fintype α] (k : ℕ) :=
  (k:ℝ) - k*(k-1:ℝ)/(Fintype.card α)

omit [Nonempty α] in
lemma credit_succ (k : ℕ) :
    credit α (k+1) = credit α k + (1 - 2*k/(Fintype.card α:ℝ)) := by
  unfold credit; push_cast; ring

lemma lit_avg (k : ℕ) :
    credit α k ≤ (words α k).avg (fun w => lit (val unitBit w)) := by
  have p := Fintype.card_pos (α := α)
  induction k with
  | zero => simp [credit,words]
  | succ k ih =>
    rw [Trial.runs_succ,Trial.interchange,credit_succ]
    have h (w : List α) (e : w.length = k) :
        lit (val unitBit w) + (1-2*k/(Fintype.card α:ℝ)) ≤
          (Trial.uniform α).avg (fun i => lit (val unitBit (i::w))) := by
      simp only [val_cons,lit_toggle,Trial.avg_add,Trial.avg_sub,Trial.avg_const,Trial.avg_mul]
      rw [Trial.avg_uniform]
      have le : lit (val unitBit w) ≤ k := by simpa [e] using lit_length w
      refine add_le_add le_rfl (sub_le_sub_left ?_ _)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (by norm_num)) (by positivity)
    refine le_trans ?_ ((Trial.runs_length ..).mono h)
    rw [Trial.avg_add,Trial.avg_const]
    exact add_le_add ih le_rfl

variable [Nonempty ι]
lemma travel_credit (α : Type) [Fintype α] [Nonempty α] (n : ℕ) :
    ((plan α ι).runs n).avg (fun s => total b 1 s (credit α)) ≤
      travel (act b (unitBit (α := α))) n := by
  rw [travel,disintegrate]
  refine Trial.mono _ fun s => ?_
  refine le_trans ?_ (Trial.mono _ (fun u => lit_size b u (foot b 1 s)))
  rw [Trial.avg_sum]
  exact sum_le_sum (fun y _ => by
    rw [fill_local b y 1 s (fun w => lit (val unitBit w))]
    exact lit_avg _)

end Cheeger.Speed.Route
