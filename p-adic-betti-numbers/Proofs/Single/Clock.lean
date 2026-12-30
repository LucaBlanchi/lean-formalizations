module

public import Proofs.Single.Embedding

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
namespace Label
variable {X : Type} {m : ℕ} [NeZero m]
abbrev V (X : Type) := FreeGroup (Bool ⊕ X)
abbrev Z (m : ℕ) (X : Type) := ZMod m × V X

def tick (m : ℕ) [NeZero m] (a : X) : Equiv.Perm (Z m X) where
  toFun := fun (x,w) => (x+1,if x+1=0 then of (.inr a)*w else w)
  invFun := fun (x,w) => (x-1,if x=0 then (of (.inr a))⁻¹*w else w)
  left_inv := by
    rintro ⟨x,w⟩; by_cases h : x+1=0 <;> simp [h]
    exact (eq_neg_of_add_eq_zero_left h).symm
  right_inv := by rintro ⟨x,w⟩; by_cases h : x=0 <;> simp [h]

lemma walk {j : ℕ} (hj : j < m) (a : X) (w : V X) :
    (tick m a ^ j) (0,w) = ((j:ZMod m),w) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (j:ZMod m)+1 ≠ 0 := by
      rw [← Nat.cast_succ]; intro e
      have hh := congrArg ZMod.val e
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt hj,ZMod.val_zero] at hh; omega
    rw [pow_succ',Equiv.Perm.mul_apply,ih (by omega)]
    simp [tick,h]

lemma lap (a : X) (w : V X) :
    (tick m a ^ m) (0,w) = (0,of (.inr a)*w) := by
  have hm := NeZero.pos m
  have e : (m-1:ℕ)+1=m := by omega
  have h : ((m-1:ℕ):ZMod m)+1=0 := by rw [← Nat.cast_succ,Nat.succ_eq_add_one,e,ZMod.natCast_self]
  rw [show tick m a ^ m = tick m a * tick m a ^ (m-1) by rw [← pow_succ',e],
      Equiv.Perm.mul_apply,walk (show m-1<m from by omega)]
  simp [tick,h]

def watch (m : ℕ) [NeZero m] : V X →* Equiv.Perm (Z m X) :=
  FreeGroup.lift (Sum.elim (fun b => Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft (of (.inl b))))
    (tick m))

def power (m : ℕ) : V X →* V X :=
  FreeGroup.lift (Sum.elim (fun b => of (.inl b)) (fun a => of (.inr a)^m))

lemma run (a w : V X) : watch m (power m a) (0,w) = (0,a*w) := by
  induction a using FreeGroup.induction_on generalizing w with
  | one => simp
  | of j =>
    rw [power,FreeGroup.lift_apply_of]
    rcases j with b|x
    · simp [watch]
    simp [watch,lap]
  | inv_of j hj =>
    rw [map_inv,map_inv]
    apply (watch m (power m (of j))).injective
    rw [← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply,hj,mul_inv_cancel_left]
  | mul a b ha hb => rw [map_mul,map_mul,Equiv.Perm.mul_apply,hb,ha,mul_assoc]

lemma power_inj : Function.Injective (power (X:=X) m) := by
  intro a b h
  have he := run (m:=m) a 1
  rw [h,run] at he
  simpa using he.symm

end Label
end PadicBetti.Single
