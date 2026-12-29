module

public import Proofs.Evaluate

@[expose] public section
open Equiv Finset
namespace ProductVolume.Singular
noncomputable section

def front (p q : ℕ) : Fin (p+1) ↪ Fin (p+q+1) :=
  ⟨fun i => ⟨i.val,by omega⟩,fun i j h => Fin.ext (congrArg (@Fin.val (p+q+1)) h)⟩

def back (p q : ℕ) : Fin (q+1) ↪ Fin (p+q+1) :=
  ⟨fun i => ⟨p+i.val,by omega⟩,fun i j h => Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (p+q+1)) h))⟩

@[simp] theorem val_front (p q : ℕ) (i : Fin (p+1)) : (front p q i).val = i.val := rfl
@[simp] theorem val_back (p q : ℕ) (i : Fin (q+1)) : (back p q i).val = p+i.val := rfl

def seam (p q : ℕ) : Fin (p+q+1) := ⟨p,by omega⟩

theorem front_mem (p q : ℕ) (i : Fin (p+q+1)) :
    i ∈ univ.map (front p q) ↔ i.val ≤ p := by
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_map.mp h
    exact Nat.le_of_lt_succ a.isLt
  · exact fun h => mem_map.mpr ⟨⟨i.val, by omega⟩,mem_univ _,rfl⟩

theorem back_mem (p q : ℕ) :
    univ.map (back p q) = insert (seam p q) (univ.map (front p q))ᶜ := by
  ext i
  rw [mem_insert, mem_compl, front_mem]
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_map.mp h
    simp only [seam,Fin.ext_iff,val_back]
    omega
  · intro h
    simp [seam,Fin.ext_iff] at h
    exact mem_map.mpr ⟨⟨i.val - p,by omega⟩,mem_univ _,Fin.ext (Nat.add_sub_of_le (by omega))⟩

def early (p q : ℕ) (i : Fin (p+1)) : Fin (p+q+2) := ⟨i.val,by omega⟩
def late (p q : ℕ) (j : Fin (q+1)) : Fin (p+q+2) := ⟨p+1+j.val,by omega⟩

theorem sum_split (p q : ℕ) (f : Fin (p+q+2) → ℝ) :
    (∑ i, f i) = (∑ i, f (early p q i)) + ∑ j, f (late p q j) := by
  let e := finCongr (show p+1+(q+1) = p+q+2 by omega)
  rw [← Equiv.sum_comp e f, Fin.sum_univ_add]
  rfl

def bigLeft (p q : ℕ) (i : Fin (p+2)) : Fin (p+q+2) := ⟨i.val, by omega⟩
def bigRight (p q : ℕ) (i : Fin (q+2)) : Fin (p+q+2) := ⟨p+i.val,by omega⟩

theorem early_front (p q : ℕ) (i : Fin (p+1)) :
    (early p q i).succAbove ∘ front p q = bigLeft p q ∘ i.castSucc.succAbove := by
  funext k
  apply Fin.ext
  simp only [Function.comp_apply,early,bigLeft,Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc,Fin.val_succ, val_front] at * <;> omega


theorem early_back (p q : ℕ) (i : Fin (p+1)) :
    (early p q i).succAbove ∘ back p q = bigRight p q ∘ (0 : Fin (q+2)).succAbove := by
  funext k
  apply Fin.ext
  simp only [Function.comp_apply,early,bigRight,Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc,Fin.val_succ, val_back,Fin.val_zero] at * <;> omega


theorem late_front (p q : ℕ) (j : Fin (q+1)) :
    (late p q j).succAbove ∘ front p q = bigLeft p q ∘ (Fin.last (p+1)).succAbove := by
  funext k
  apply Fin.ext
  simp only [Function.comp_apply,late,bigLeft,Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc,Fin.val_succ, val_front,Fin.val_last] at * <;> omega


theorem late_back (p q : ℕ) (j : Fin (q+1)) :
    (late p q j).succAbove ∘ back p q = bigRight p q ∘ j.succ.succAbove := by
  funext k
  apply Fin.ext
  simp only [Function.comp_apply,late,bigRight,Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc,Fin.val_succ, val_back] at * <;> omega


end
end ProductVolume.Singular
