module

public import Proofs.Contractive
public import Proofs.JointCovers

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter SemidirectProduct CategoryTheory ProfiniteFibres.Dilation Bounded
variable {A B D : Type} [CommGroup A] [Group B] [Group D]
def Sections (α β : B →* MulAut A) :=
  IsometricComparison (rightHom (φ:=α)) ∧ IsometricComparison (rightHom (φ:=β)) ∧
  ∃ (f : Ext α →* Ext β) (g : Ext β →* Ext α),
    Contractive f ∧ Contractive g ∧ Compatible (g.comp f) ∧ Compatible (f.comp g) ∧
    ∀ (U : Subgroup A) (h : Uniform U) (V : Subgroup B),
      (∀ x ∈ slice α h V, f x ∈ slice β h V) ∧
      (∀ y ∈ slice β h V, g y ∈ slice α h V) ∧
      (∀ x : Ext α, f x = ⟨1,x.right⟩) ∧ (∀ y : Ext β, g y = ⟨1,y.right⟩)

theorem projected (α : B →* MulAut A) :
    Projection ((SemidirectProduct.inr (φ:=α)).comp rightHom) := by
  refine ⟨fun _ => rfl,?_⟩
  intro x y hx hy
  have hx' : x.right = 1 := congrArg SemidirectProduct.right hx
  have hy' : y.right = 1 := congrArg SemidirectProduct.right hy
  apply SemidirectProduct.ext <;> simp [hx',hy',mul_comm]

theorem sections (α β : B →* MulAut A) : Sections α β := by
  exact ⟨compare_right α rightHom_surjective (fun _ hx => hx),
    compare_right β rightHom_surjective (fun _ hx => hx),
    SemidirectProduct.inr.comp rightHom,SemidirectProduct.inr.comp rightHom,
    contractive _,contractive _,compatible (projected α),compatible (projected β),
    fun U _ _ => ⟨fun _ hx => ⟨U.one_mem,hx.2⟩,fun _ hx => ⟨U.one_mem,hx.2⟩,
      fun _ => rfl,fun _ => rfl⟩⟩

end ProfiniteFibres.Tower
