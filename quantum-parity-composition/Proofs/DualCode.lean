module
public import Proofs.Walsh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Characters on the annihilator of a binary code. -/
@[expose] public section
noncomputable section
namespace ParityComposition
namespace Code
open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] [DecidableEq A] {q r j : ℕ}
variable {D C H : Finset (Finset A)}


theorem complete (h : lin D) (x : Cube A) :
    ∑ i ∈ D, mask i x = if test D x then (#D:ℝ) else 0 := by
  by_cases e : test D x = true
  · have u : ∀ i ∈ D, mask i x = 1 := by simpa [test] using e
    simpa [e] using (sum_congr (s₁:=D) rfl u)
  have f : ¬ ∀ i ∈ D, mask i x = 1 := by simpa [test] using e
  push Not at f
  obtain ⟨i,hi,hu⟩ := f
  have n : mask i x = -1 := (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [sq,square,one_pow] : (mask i x)^2 = (1:ℝ)^2)).resolve_left hu
  have t : ∑ j ∈ D, mask j x = ∑ j ∈ D, mask (i ∆ j) x :=
    sum_bij' (fun j _ => i ∆ j) (fun j _ => i ∆ j) (fun j hj => h.2 _ hi _ hj)
      (fun j hj => h.2 _ hi _ hj) (fun _ _ => cancel _ _) (fun _ _ => cancel _ _)
        (fun j _ => by rw [cancel])
  simp only [xor,n,neg_one_mul,sum_neg_distrib] at t
  rw [ite_eq_right e]
  linarith

theorem size (h : lin D) :
    (∑ x : Cube A, if test D x then (1:ℝ) else 0) * #D = Fintype.card (Cube A) := by
  rw [sum_mul]
  simp only [ite_mul,one_mul,zero_mul,← complete h]
  rw [sum_comm,sum_eq_single_of_mem ∅ h.1]
  · simp [mask]
  intro s _ hs
  simpa [hat,inner] using
    (vanishing (A:=A) (q:=0) (low_constant 1) (card_pos.mpr (nonempty_iff_ne_empty.mpr hs)))

def restrict (D : Finset (Finset A)) (f : Vec (Cube A)) (x : Cube A) :=
  if test D x then f x else 0

theorem shift_avg (h : lin D) (s : Finset A) (f : Vec (Cube A)) :
    ∑ u ∈ D, hat f (u ∆ s) = #D * hat (restrict D f) s := by
  simp only [hat,inner,xor]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul,← sum_mul,complete h]
  cases e : test D x <;>simp [restrict,e,mul_assoc]

theorem restricted_sum (f : Vec (Cube A)) (h : lin D) :
    ∑ s, (∑ u ∈ D, hat f (u ∆ s))^2 = (#D:ℝ)^2 * (2^Fintype.card A * inner (restrict D f) (restrict D f)) := by
  simp only [shift_avg h,mul_pow,← mul_sum]
  rw [← parseval]
  simp [sq]

theorem double_sum (D : Finset (Finset A)) (f : Vec (Cube A)) :
    ∑ s, ∑ u ∈ D, (hat f (u ∆ s))^2 = #D * (2^Fintype.card A * inner f f) := by
  rw [sum_comm]
  have e (u : Finset A) : ∑ s, (hat f (u ∆ s))^2 = 2^Fintype.card A * inner f f := by
    refine ((shift u).sum_comp (fun s => (hat f s)^2)).trans ?_
    simp only [sq,parseval]
  simp only [e,sum_const,nsmul_eq_mul]

theorem compression (h : lin D) {l : ℕ} (hm : ∀ s : Finset A, #{u ∈ D | #(u ∆ s) ≤ r} ≤ l)
    {f : Vec (Cube A)} (hf : f ∈ low A (r+1)) :
    #D * inner (restrict D f) (restrict D f) ≤ (l:ℝ) * inner f f := by
  have z (s : Finset A) : (∑ u ∈ D, hat f (u ∆ s))^2 ≤
      (l:ℝ) * ∑ u ∈ D, (hat f (u ∆ s))^2 := by
    let T := {u ∈ D | #(u ∆ s) ≤ r}
    let v := fun u => hat f (u ∆ s)
    have e : ∑ u ∈ D, v u = ∑ u ∈ T, (1:ℝ)*v u := by
      simp only [one_mul]
      exact (sum_subset (filter_subset _ _) (fun u hu he => vanishing hf
        (lt_of_not_ge (fun ht => he (mem_filter.mpr ⟨hu,ht⟩))))).symm
    rw [e]
    refine (sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) v).trans ?_
    exact mul_le_mul (by simp;exact hm s)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have e := sum_le_sum (s:=univ) (fun s _ => z s)
  rw [restricted_sum _ h,← mul_sum,double_sum] at e
  have p := card_pos.mpr (show D.Nonempty from ⟨∅,h.1⟩)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < #D * 2^Fintype.card A by positivity)
  linarith only [e]

end Code
end ParityComposition
