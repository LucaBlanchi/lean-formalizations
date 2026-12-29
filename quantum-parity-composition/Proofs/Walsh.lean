module
public import Proofs.CodeDefs
public import Proofs.Approx
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Character sums and Parseval on finite cubes. -/
@[expose] public section
noncomputable section
namespace ParityComposition
namespace Code
open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] [DecidableEq A] {q r j : ℕ}
variable {D C H : Finset (Finset A)}


omit [Fintype A] in
theorem cancel (s t : Finset A) : s ∆ (s ∆ t) = t := by
  rw [← symmDiff_assoc,symmDiff_self,bot_symmDiff]

def shift (s : Finset A) : Finset A ≃ Finset A :=
  ⟨(s ∆ ·),(s ∆ ·),cancel s,cancel s⟩

omit [Fintype A] [DecidableEq A] in
theorem square (s : Finset A) (x : Cube A) : mask s x * mask s x = 1 := by
  simp [mask,← prod_mul_distrib]

omit [Fintype A] [DecidableEq A] in
theorem abs_mask (s : Finset A) (x : Cube A) : |mask s x| = 1 := by
  simp [mask,abs_prod]

theorem xor (s t : Finset A) (x : Cube A) :
    mask (s ∆ t) x = mask s x * mask t x := by
  have g (s : Finset A) : mask s x = ∏ i, if i ∈ s then sign (x i) else 1 := by
    simp [mask]
  rw [g,g,g,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by by_cases h : i ∈ s <;>by_cases k : i ∈ t <;>
    simp [mem_symmDiff,h,k]

theorem delta (x y : Cube A) :
    ∑ s : Finset A, mask s x * mask s y = if x=y then 2^Fintype.card A else 0 := by
  by_cases h : x=y
  · subst y;simp [square,Fintype.card_finset]
  rw [ite_eq_right h]
  obtain ⟨i,n⟩ := Function.ne_iff.mp h
  have e : sign (x i) * sign (y i) = -1 := by cases a : x i <;> cases b : y i <;>simp_all
  have g := (shift {i}).sum_comp (fun s => mask s x * mask s y)
  have k (s : Finset A) : mask (shift {i} s) x * mask (shift {i} s) y = -(mask s x * mask s y) := by
    change mask ({i} ∆ s) x * mask ({i} ∆ s) y = _
    rw [xor,xor,mul_mul_mul_comm]
    simp only [mask,prod_singleton,e,neg_one_mul]
  simp only [k,sum_neg_distrib] at g
  linarith

def hat (f : Vec (Cube A)) (s : Finset A) := inner (mask s) f

theorem invert (f : Vec (Cube A)) (x : Cube A) :
    ∑ s : Finset A, mask s x * hat f s = 2^Fintype.card A * f x := by
  simp only [hat,inner,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,delta,ite_mul,zero_mul]
  simp

theorem parseval (f : Vec (Cube A)) :
    ∑ s : Finset A, hat f s * hat f s = 2^Fintype.card A * inner f f := by
  have e (s) : hat f s * hat f s = ∑ x, mask s x * hat f s * f x := by
    conv => lhs; lhs;unfold hat inner
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp only [e]
  rw [sum_comm]
  simp only [← sum_mul,invert]
  simp only [inner,mul_sum,mul_assoc]

theorem vanishing {f : Vec (Cube A)} (h : f ∈ low A (q+1)) {s : Finset A} (p : q < #s) :
    hat f s = 0 := by
  unfold hat
  induction h using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [add_right,a,b,add_zero]
  | smul _ _ _ h => rw [scale_right,h,mul_zero]
  | mem u hu =>
    obtain ⟨n,hn,a,rfl⟩ := hu
    have hh : ¬ s ⊆ univ.image a := by
      intro e
      have := (card_le_card e).trans card_image_le
      rw [card_univ,Fintype.card_fin] at this;omega
    obtain ⟨i,hi,ha⟩ := not_subset.mp hh
    simp only [mem_image,mem_univ,true_and,not_exists] at ha
    have g (x) : character a (flip i x) = character a x :=
      prod_congr rfl fun j _ => by simp [flip,ha j]
    have k (x) : mask s (flip i x) = -mask s x := by
      rw [mask,mask,← mul_prod_erase _ _ hi,← mul_prod_erase _ (fun j => sign (x j)) hi]
      have he : ∏ j ∈ s.erase i, sign (flip i x j) = ∏ j ∈ s.erase i, sign (x j) :=
        prod_congr rfl fun j hj => by simp [flip,(mem_erase.mp hj).1]
      rw [he]
      cases h : x i <;>simp [flip,h]
    have e := (flip i).sum_comp (fun x => mask s x * character a x)
    simp only [k,g,neg_mul,sum_neg_distrib] at e
    unfold inner;linarith

end Code
end ParityComposition
