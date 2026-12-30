module

public import Proofs.CommutingOrbits

@[expose] public noncomputable section

namespace ProfiniteFibres.FreeBase
open Classical

open Monoid SemidirectProduct
variable {X Y K : Type} [Group K]

abbrev Letters (X K : Type) := K × X
abbrev Free (X K : Type) := FreeGroup (Letters X K)

def place (X : Type) (k : K) : Letters X K ≃ Letters X K :=
  Equiv.prodCongr (Equiv.mulLeft k) (Equiv.refl X)

def shift (X K : Type) [Group K] : K →* MulAut (Free X K) where
  toFun k := FreeGroup.freeGroupCongr (place X k)
  map_one' := by
    apply MulEquiv.ext
    intro w
    change FreeGroup.map (place X (1:K)) w = w
    rw [show (place X (1:K) : Letters X K → _) = id from by ext <;> simp [place],FreeGroup.map.id]
  map_mul' a b := by
    apply MulEquiv.ext
    intro w
    change FreeGroup.map (place X (a*b)) w = FreeGroup.map (place X a) (FreeGroup.map (place X b) w)
    rw [FreeGroup.map.comp,show (place X (a*b) : Letters X K → _) = place X a ∘ place X b from
      by ext <;> simp [place,mul_assoc]]

abbrev Regular (X K : Type) [Group K] := SemidirectProduct (Free X K) K (shift X K)

@[simp] lemma shift_apply (k l : K) (x : X) :
    shift X K k (FreeGroup.of (l,x)) = FreeGroup.of (k*l,x) := FreeGroup.map.of

def seed (X K : Type) [Group K] : FreeGroup X →* Free X K :=
  FreeGroup.map (fun x => (1,x))

def into (X K : Type) [Group K] : Coprod (FreeGroup X) K →* Regular X K :=
  Coprod.lift (SemidirectProduct.inl.comp (seed X K)) SemidirectProduct.inr

def moves (X K : Type) [Group K] : Free X K →* Coprod (FreeGroup X) K :=
  FreeGroup.lift fun p => MulAut.conj (Coprod.inr p.1) (Coprod.inl (FreeGroup.of p.2))

def out (X K : Type) [Group K] : Regular X K →* Coprod (FreeGroup X) K :=
  SemidirectProduct.lift (moves X K) Coprod.inr (by
    intro k; apply FreeGroup.ext_hom; rintro ⟨l,x⟩
    simp [moves,MulAut.conj_apply,mul_assoc])

lemma into_left (x : X) : into X K (Coprod.inl (FreeGroup.of x)) =
    SemidirectProduct.inl (FreeGroup.of (1,x)) := by
  rw [into,Coprod.lift_apply_inl,MonoidHom.comp_apply,seed,FreeGroup.map.of]

lemma into_right (k : K) : into X K (Coprod.inr k) = SemidirectProduct.inr k := by
  rw [into,Coprod.lift_apply_inr]

def regular_equiv (X K : Type) [Group K] : Coprod (FreeGroup X) K ≃* Regular X K := by
  refine MonoidHom.toMulEquiv (into X K) (out X K) ?_ ?_
  · apply Coprod.hom_ext
    · apply FreeGroup.ext_hom; intro x
      simp only [MonoidHom.comp_apply,into_left,out,SemidirectProduct.lift_inl]
      simp [moves]
    · ext k; simp [out,into_right,SemidirectProduct.lift_inr]
  have h : ((into X K).comp (out X K)).comp SemidirectProduct.inl = SemidirectProduct.inl := by
    apply FreeGroup.ext_hom
    rintro ⟨k,x⟩
    simp only [MonoidHom.comp_apply,out,SemidirectProduct.lift_inl,moves,FreeGroup.lift_apply_of,
      MulAut.conj_apply,map_mul,map_inv,into_left,into_right]
    rw [← map_inv,← SemidirectProduct.inl_aut,shift_apply,mul_one]
  apply MonoidHom.ext
  intro w
  rw [← inl_left_mul_inr_right w,map_mul,show ((into X K).comp (out X K)) (SemidirectProduct.inl w.left) =
    SemidirectProduct.inl w.left from DFunLike.congr_fun h _]
  simp [out,SemidirectProduct.lift_inr,into_right]

end ProfiniteFibres.FreeBase
