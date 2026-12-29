module

public import Proofs.Finite
public import Mathlib.GroupTheory.FinitelyPresentedGroup

@[expose] public noncomputable section

namespace ProfiniteFibres

open Monoid SemidirectProduct

variable {W A D : Type} [Group W] [Group A] [Group D]

lemma extends_generators (α : W →* MulAut A) (f : A →* D) (g : W →* D)
    {S : Set A} {T : Set W} (hS : Subgroup.closure S = ⊤) (hT : Subgroup.closure T = ⊤)
    (h : ∀ a ∈ S, ∀ b ∈ T, f (α b a) = MulAut.conj (g b) (f a)) (b : W) :
    f.comp (α b).toMonoidHom = (MulAut.conj (g b)).toMonoidHom.comp f := by
  have hb : b ∈ Subgroup.closure T := by rw [hT]; trivial
  induction hb using Subgroup.closure_induction with
  | mem x hx => exact MonoidHom.eq_of_eqOn_dense hS (fun a ha => h a ha x hx)
  | one => ext; simp
  | mul x y _ _ hx hy =>
    apply MonoidHom.ext
    intro a
    have ex := DFunLike.congr_fun hx (α y a)
    have ey := DFunLike.congr_fun hy a
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom] at ex ey
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,map_mul,MulAut.mul_apply,ex,ey]
  | inv x _ hx =>
    apply MonoidHom.ext
    intro a
    have ex := DFunLike.congr_fun hx (α x⁻¹ a)
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,map_inv] at ex ⊢
    rw [MulAut.apply_inv_self] at ex
    rw [ex,MulAut.inv_apply_self]

def collapse (α : W →* MulAut A) : Coprod A W →* SemidirectProduct A W α :=
  Coprod.lift SemidirectProduct.inl SemidirectProduct.inr

def slides (α : W →* MulAut A) (p : A × W) : Coprod A W :=
  Coprod.inl (α p.2 p.1) * ((MulAut.conj (Coprod.inr p.2)) (Coprod.inl p.1))⁻¹

lemma collapse_onto (α : W →* MulAut A) : Function.Surjective (collapse α) := by
  rintro ⟨a,w⟩
  exact ⟨Coprod.inl a * Coprod.inr w,by rw [collapse,map_mul,Coprod.lift_apply_inl,
    Coprod.lift_apply_inr,← mk_eq_inl_mul_inr]⟩

lemma slides_kernel (α : W →* MulAut A) {S : Set A} {T : Set W}
    (hS : Subgroup.closure S = ⊤) (hT : Subgroup.closure T = ⊤) :
    Subgroup.normalClosure (slides α '' (S ×ˢ T)) = (collapse α).ker := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨⟨a,b⟩,_,rfl⟩
    rw [SetLike.mem_coe,MonoidHom.mem_ker]
    simp [collapse,slides,MulAut.conj_apply,SemidirectProduct.inl_aut]
  let K := Subgroup.normalClosure (slides α '' (S ×ˢ T))
  let p := QuotientGroup.mk' K
  let f := p.comp Coprod.inl
  let g := p.comp Coprod.inr
  have hv : ∀ a ∈ S, ∀ b ∈ T, f (α b a) = MulAut.conj (g b) (f a) := by
    intro a ha b hb
    have he : p (slides α (a,b)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨(a,b),⟨ha,hb⟩,rfl⟩)
    rw [slides,map_mul,map_inv,mul_inv_eq_one] at he
    simpa [f,g,MulAut.conj_apply] using he
  let l := SemidirectProduct.lift f g (extends_generators α f g hS hT hv)
  have he : l.comp (collapse α) = p := by
    apply Coprod.hom_ext <;> apply MonoidHom.ext <;> intro t <;>
      simp [l,collapse,SemidirectProduct.lift_inl,SemidirectProduct.lift_inr,f,g]
  intro x hx
  have hh : collapse α x = 1 := hx
  apply (QuotientGroup.eq_one_iff (N:=K) _).mp
  change p x = 1
  rw [← he,MonoidHom.comp_apply,hh,map_one]

lemma generated (A : Type) [Group A] [h : Group.IsFinitelyPresented A] : Group.FG A := by
  obtain ⟨n,f,hf,_⟩ := h.out
  exact IsMulFG.of_surjective f hf

theorem finite_extension [Group.IsFinitelyPresented A] [Group.IsFinitelyPresented W]
    (α : W →* MulAut A) : Group.IsFinitelyPresented (SemidirectProduct A W α) := by
  obtain ⟨S,hS,hs⟩ := Group.fg_iff.mp (generated A)
  obtain ⟨T,hT,ht⟩ := Group.fg_iff.mp (generated W)
  exact Group.IsFinitelyPresented.of_surjective _ (collapse_onto α)
    ⟨_,(hs.prod ht).image _,slides_kernel α hS hT⟩

end ProfiniteFibres
