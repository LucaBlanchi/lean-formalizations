module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public noncomputable section

namespace PadicBetti.Power.Grid

open FreeGroup (of)
variable {m : ℕ} [NeZero m]
abbrev Deck (m : ℕ) := FreeGroup (ZMod m × Bool)
abbrev State (m : ℕ) := ZMod m × ZMod m × Deck m

def horizontal (m : ℕ) [NeZero m] : Equiv.Perm (State m) where
  toFun := fun (x,y,w) => (x+1,y,if x+1=0 then of (y,true)*w else w)
  invFun := fun (x,y,w) => (x-1,y,if x=0 then (of (y,true))⁻¹*w else w)
  left_inv := by rintro ⟨x,y,w⟩; by_cases h : x+1=0 <;> simp [h]; exact (eq_neg_of_add_eq_zero_left h).symm
  right_inv := by rintro ⟨x,y,w⟩; by_cases h : x=0 <;> simp [h]

def vertical (m : ℕ) [NeZero m] : Equiv.Perm (State m) where
  toFun := fun (x,y,w) => (x,y+1,if y+1=0 then of (x,false)*w else w)
  invFun := fun (x,y,w) => (x,y-1,if y=0 then (of (x,false))⁻¹*w else w)
  left_inv := by rintro ⟨x,y,w⟩; by_cases h : y+1=0 <;> simp [h]; exact (eq_neg_of_add_eq_zero_left h).symm
  right_inv := by rintro ⟨x,y,w⟩; by_cases h : y=0 <;> simp [h]

lemma walk {j : ℕ} (hj : j < m) (x : ZMod m) (w : Deck m) :
    (horizontal m ^ j) (0,x,w) = ((j:ZMod m),x,w) ∧ (vertical m ^ j) (x,0,w) = (x,(j:ZMod m),w) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (j:ZMod m)+1 ≠ 0 := by
      rw [← Nat.cast_succ]; intro e
      have hh := congrArg ZMod.val e
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt hj,ZMod.val_zero] at hh; omega
    obtain ⟨u,v⟩ := ih (by omega)
    rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,u,v]
    change ((j:ZMod m)+1,x,if (j:ZMod m)+1=0 then _ else _) = _ ∧
      (x,(j:ZMod m)+1,if (j:ZMod m)+1=0 then _ else _) = _
    simp [h]

lemma loop (x : ZMod m) (w : Deck m) :
    (horizontal m ^ m) (0,x,w) = (0,x,of (x,true)*w) ∧
    (vertical m ^ m) (x,0,w) = (x,0,of (x,false)*w) := by
  have hm := NeZero.pos m
  have e : (m-1:ℕ)+1=m := by omega
  have h : ((m-1:ℕ):ZMod m)+1=0 := by rw [← Nat.cast_succ,Nat.succ_eq_add_one,e,ZMod.natCast_self]
  obtain ⟨u,v⟩ := walk (show m-1<m from by omega) x w
  rw [show horizontal m ^ m = horizontal m * horizontal m ^ (m-1) by rw [← pow_succ',e],
      show vertical m ^ m = vertical m * vertical m ^ (m-1) by rw [← pow_succ',e],
      Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,u,v]
  simp [horizontal,vertical,h]

lemma around (x : ZMod m) (w : Deck m) :
    (horizontal m ^ m) (x,x,w) = (x,x,of (x,true)*w) ∧
    (vertical m ^ m) (x,x,w) = (x,x,of (x,false)*w) := by
  have tt (a : Deck m) := walk x.val_lt x a
  simp only [ZMod.natCast_zmod_val] at tt
  constructor
  · rw [← (tt w).1,← Equiv.Perm.mul_apply,← pow_add,add_comm,pow_add,
      Equiv.Perm.mul_apply,(loop x w).1,(tt _).1]
  · rw [← (tt w).2,← Equiv.Perm.mul_apply,← pow_add,add_comm,pow_add,
      Equiv.Perm.mul_apply,(loop x w).2,(tt _).2]

end PadicBetti.Power.Grid
