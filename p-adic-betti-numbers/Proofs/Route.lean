module

public import Proofs.Torus
public import Proofs.Amalgam
public import Mathlib.Data.Fintype.EquivFin

@[expose] public noncomputable section

namespace PadicBetti.Power.Grid

open FreeGroup (of)
variable {m : ℕ} [NeZero m]

def act (m : ℕ) [NeZero m] : FreeGroup Bool →* Equiv.Perm (State m) :=
  FreeGroup.lift fun b => if b then horizontal m else vertical m

def route (x : ZMod m) := (of false)^x.val * (of true)^x.val
def loopAt (x : ZMod m) (b : Bool) := (route x)⁻¹ * ((of b)^m * route x)

lemma arrive (x : ZMod m) (w : Deck m) : act m (route x) (0,0,w) = (x,x,w) := by
  have ha := (walk x.val_lt 0 w).1
  have hb := (walk x.val_lt x w).2
  simp only [ZMod.natCast_zmod_val] at ha hb
  simp [route,act,ha,hb]

lemma track (x : ZMod m) (b : Bool) (w : Deck m) :
    act m (loopAt x b) (0,0,w) = (0,0,of (x,b)*w) := by
  rw [loopAt,map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,arrive]
  apply (act m (route x)).injective
  rw [← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply,arrive,map_pow]
  cases b
  · exact (around x w).2
  · exact (around x w).1

def encode (m : ℕ) [NeZero m] : Deck m →* FreeGroup Bool :=
  FreeGroup.lift fun a => loopAt a.1 a.2

lemma decode (a w : Deck m) : act m (encode m a) (0,0,w) = (0,0,a*w) := by
  induction a using FreeGroup.induction_on generalizing w with
  | one => simp
  | of j => rw [encode,FreeGroup.lift_apply_of,track]
  | inv_of j hj =>
    rw [map_inv,map_inv]
    apply (act m (encode m (of j))).injective
    rw [← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply,hj,mul_inv_cancel_left]
  | mul a b ha hb => rw [map_mul,map_mul,Equiv.Perm.mul_apply,hb,ha,mul_assoc]

lemma injective : Function.Injective (encode m) := by
  intro a b h
  have he := decode a 1
  rw [h,decode] at he
  simpa using he.symm

variable {I A : Type}

def pick (f : I ⊕ Core I A ↪ ZMod m) : Hub I A → ZMod m × Bool
  | .inl (i,b) => (f (.inl i),b)
  | .inr a => (f (.inr a),true)

end PadicBetti.Power.Grid
