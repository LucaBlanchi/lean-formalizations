module

public import Proofs.RegularIndependent
public import Proofs.ScaledGenus

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

open Monoid SemidirectProduct FreeBase
variable {Y K : Type} [Group K] (δ : Torus →* MulAut K)

abbrev Delta := SemidirectProduct K Torus δ

def on_K (Y : Type) (δ : Torus →* MulAut K) : Torus →* MulAut (BaseK Y K) where
  toFun t := (MulEquiv.refl (Base Y)).coprodCongr (δ t)
  map_one' := by
    apply MulEquiv.ext
    intro x; induction x using Coprod.induction_on with
    | inl a => simp
    | inr b => simp
    | mul x y hx hy => rw [map_mul _ x y,map_mul _ x y,hx,hy]
  map_mul' t u := by
    apply MulEquiv.ext
    intro x; induction x using Coprod.induction_on with
    | inl a => simp
    | inr b => simp
    | mul x y hx hy => rw [map_mul _ x y,map_mul _ x y,hx,hy]

abbrev Total (Y : Type) (δ : Torus →* MulAut K) := SemidirectProduct (BaseK Y K) Torus (on_K Y δ)

def forgetK (Y K : Type) [Group K] : BaseK Y K →* Base Y := Coprod.lift (MonoidHom.id _) 1
def forgetB (Y K : Type) [Group K] : BaseK Y K →* K := Coprod.lift 1 (MonoidHom.id _)

lemma on_left (u : Torus) (b : Base Y) : on_K Y δ u (Coprod.inl b) = Coprod.inl b := by
  simp [on_K]

lemma on_right (u : Torus) (k : K) : on_K Y δ u (Coprod.inr k) = Coprod.inr (δ u k) := by
  simp [on_K]

def proj (Y : Type) (δ : Torus →* MulAut K) : Total Y δ →* Base Y :=
  SemidirectProduct.lift (forgetK Y K) 1 (by
    intro u
    apply Coprod.hom_ext <;> apply MonoidHom.ext <;> intro a <;> simp [on_left,on_right,forgetK])

def retract (Y : Type) (δ : Torus →* MulAut K) : Total Y δ →* Delta δ :=
  SemidirectProduct.map (forgetB Y K) (MonoidHom.id _) (by
    intro u
    apply Coprod.hom_ext <;> apply MonoidHom.ext <;> intro a <;> simp [on_left,on_right,forgetB])

def sectionK (Y : Type) (δ : Torus →* MulAut K) : Delta δ →* Total Y δ :=
  SemidirectProduct.map Coprod.inr (MonoidHom.id _) (by intro u; exact MonoidHom.ext (fun k => (on_right δ u k).symm))

lemma retract_section (x : Delta δ) : retract Y δ (sectionK Y δ x) = x := by
  ext <;> simp [retract,sectionK,forgetB]

lemma proj_eq (x : Total Y δ) : proj Y δ x = forgetK Y K x.left := by
  simp [proj,SemidirectProduct.lift]

lemma proj_onto (Y : Type) : Function.Surjective (proj Y δ) :=
  fun x => ⟨SemidirectProduct.inl (Coprod.inl x),by simp [proj_eq,forgetK]⟩

lemma proj_zero (Y : Type) (u : Torus) : proj Y δ (SemidirectProduct.inr u) = 1 := by
  simp [proj_eq]

def across_twist (Y K : Type) [Group K] (v : FreeGroup Y) : BaseK Y K ≃* BaseK Y K :=
  (twist v).coprodCongr (MulEquiv.refl K)

def full_twist (Y : Type) (δ : Torus →* MulAut K) (v : FreeGroup Y) :
    Total Y δ ≃* Total Y δ := SemidirectProduct.congr (across_twist Y K v) (MulEquiv.refl _)
  (by
    intro u; apply MulEquiv.ext; intro x
    induction x using Coprod.induction_on with
    | inl a => simp [across_twist,on_left]
    | inr b => simp [across_twist,on_right]
    | mul x y hx hy => rw [map_mul _ x y,map_mul _ x y,hx,hy])

lemma twist_proj (v : FreeGroup Y) (x : Total Y δ) :
    proj Y δ (full_twist Y δ v x) = twist v (proj Y δ x) := by
  rw [proj_eq,proj_eq]
  change forgetK Y K (across_twist Y K v x.left) = _
  induction x.left using Coprod.induction_on with
  | inl a => simp [across_twist,forgetK]
  | inr b => simp [across_twist,forgetK]
  | mul x y hx hy => rw [map_mul,map_mul,map_mul,map_mul,hx,hy]

lemma allows (Y : Type) : Allows (proj Y δ) rightHom :=
  fun v => ⟨full_twist Y δ v,twist_proj δ v,fun _ => rfl⟩

end ProfiniteFibres.Dilation
