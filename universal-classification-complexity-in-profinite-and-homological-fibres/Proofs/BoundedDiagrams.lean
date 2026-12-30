module

public import Proofs.Common

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical
open CategoryTheory Bounded
variable {G H I D P A : Type} [Group G] [Group H] [Group D] [Group P] [CommGroup A]

def BoundedDiagrams (q : P →* D) (α β : P →* MulAut A) :=
  ∃ e : Hat (Ext α) ≅ Hat (Ext β),
    (∀ (I : Type) (W : I → Subgroup D) [∀ i, (W i).FiniteIndex],
      Common e (fun i => (W i).comap (q.comp SemidirectProduct.rightHom))) ∧
    ∀ (I : Type) [Finite I] (U : I → Subgroup (Ext β)) [∀ i, (U i).FiniteIndex],
      Common e U

theorem compare_diagrams {q : P →* D} {α β : P →* MulAut A} (h : Diagrams q α β) :
    BoundedDiagrams q α β := by
  obtain ⟨e,he,hf⟩ := h
  refine ⟨e,?_,?_⟩
  · intro T W _
    let p : Ext α →* P := SemidirectProduct.rightHom
    let p' : Ext β →* P := SemidirectProduct.rightHom
    have ha := compare_right α (p:=p) SemidirectProduct.rightHom_surjective (fun _ hx => hx)
    have hb := compare_right β (p:=p') SemidirectProduct.rightHom_surjective (fun _ hx => hx)
    exact ⟨P,inferInstance,p,p',fun i => (W i).comap q,ha,hb,relative ha,relative hb,
      fun i => ⟨inferInstance,inferInstance,rfl,he (W i)⟩⟩
  intro T _ U _
  obtain ⟨b,_,h⟩ := hf T U
  exact common_of_change α β e U b h

end ProfiniteFibres.Dilation
