module

public import Proofs.Recognition
public import Mathlib.Algebra.Group.Torsion

@[expose] public noncomputable section

namespace ProfiniteFibres

open SemidirectProduct

/-- No finite-index subgroup has a nontrivial abelian normal subgroup. -/
def TrivialRadical (W : Type) [Group W] :=
  ∀ (K : Subgroup W) [K.FiniteIndex] (w : W), w ∈ K →
    (∀ x ∈ K, w * (x*w*x⁻¹) = (x*w*x⁻¹) * w) → w = 1

variable {W A : Type} [Group W] [CommGroup A] {α β : W →* MulAut A}

abbrev Ext (α : W →* MulAut A) := SemidirectProduct A W α

def down (K : Subgroup (Ext α)) : K →* W := rightHom.comp K.subtype

lemma down_at (K : Subgroup (Ext α)) (x : K) : down K x = x.val.right := rfl

instance down_finite (K : Subgroup (Ext α)) [K.FiniteIndex] : (down K).range.FiniteIndex := by
  have hh : Function.Surjective (rightHom (φ:=α)) := fun b => ⟨inr b,rfl⟩
  rw [down,MonoidHom.range_comp,Subgroup.range_subtype]
  exact Subgroup.FiniteIndex.map_of_surjective K hh

lemma down_surj {U V : Type} [Group U] [Group V] (f : U →* V) {X : Type}
    [Group X] (g : X →* U) (hg : Function.Surjective g) : (f.comp g).range = f.range := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨g x,rfl⟩
  · rintro ⟨u,rfl⟩; obtain ⟨x,rfl⟩ := hg u; exact ⟨x,rfl⟩

lemma fibre_identity {x : Ext α} (h : x.right = 1) : x = inl x.left := by
  obtain ⟨x,t⟩ := x
  change t = 1 at h
  subst t; rfl

lemma fibre_commute (K : Subgroup (Ext α)) {x y : K} (hx : down K x = 1) (hy : down K y = 1) :
    x*y=y*x := by
  apply Subtype.ext
  change x.val*y.val=y.val*x.val
  rw [fibre_identity (x:=x.val) hx,fibre_identity (x:=y.val) hy,← map_mul,← map_mul,mul_comm]

lemma kills_fibre (h : TrivialRadical W) {K : Subgroup (Ext α)} {L : Subgroup (Ext β)}
    [L.FiniteIndex] (e : K ≃* L) {x : K} (hx : down K x = 1) : down L (e x) = 1 := by
  apply h (down L).range _ ⟨_,rfl⟩
  rintro _ ⟨y,rfl⟩
  obtain ⟨y,rfl⟩ := e.surjective y
  have hy : down K (y*x*y⁻¹) = 1 := by simp [hx]
  have he := congrArg ((down L).comp e.toMonoidHom) (fibre_commute K hx hy)
  simpa only [map_mul,map_inv,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom] using he

def scale (K : Subgroup (Ext α)) := K.normalCore.index

lemma scale_ne (K : Subgroup (Ext α)) [K.FiniteIndex] : scale K ≠ 0 :=
  Subgroup.FiniteIndex.index_ne_zero

def up (K : Subgroup (Ext α)) : A →* K :=
  (inl.comp (powMonoidHom (scale K))).codRestrict K (fun a =>
    K.normalCore_le (by rw [MonoidHom.comp_apply,powMonoidHom_apply,map_pow]
                        exact K.normalCore.pow_index_mem _))

@[simp] lemma up_val (K : Subgroup (Ext α)) (a : A) : (up K a).val = inl (a ^ scale K) := rfl

@[simp] lemma down_up (K : Subgroup (Ext α)) (a : A) : down K (up K a) = 1 := rfl

lemma up_injective [IsMulTorsionFree A] (K : Subgroup (Ext α)) [K.FiniteIndex] :
    Function.Injective (up K) := by
  intro x y he
  exact pow_left_injective (scale_ne K) (inl_injective (φ:=α) (congrArg Subtype.val he))

lemma conjugate_inl (x : Ext α) (a : A) :
    x * inl a * x⁻¹ = inl (α x.right a) := by
  rw [mul_inv_eq_iff_eq_mul]
  obtain ⟨b,w⟩ := x
  change (⟨b * α w a,w*1⟩ : Ext α) = ⟨α w a * α 1 b,1*w⟩
  simp [mul_comm]

lemma conjugate_up {K : Subgroup (Ext α)} (x : K) (a : A) :
    x * up K a * x⁻¹ = up K (α (down K x) a) := by
  apply Subtype.ext
  change x.val * inl (a ^ scale K) * x.val⁻¹ = inl (α x.val.right a ^ scale K)
  rw [conjugate_inl,map_pow]

end ProfiniteFibres
