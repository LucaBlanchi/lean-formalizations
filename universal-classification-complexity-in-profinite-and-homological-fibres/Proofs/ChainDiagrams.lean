module

public import Proofs.Preserves
public import Proofs.ScaledGroups

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical
open CategoryTheory Bounded
variable {G H I D P A : Type} [Group G] [Group H] [Group D] [Group P] [CommGroup A]

def ChainDiagrams (G H : Type) [Group G] [Group H] :=
  ∃ e : Hat G ≅ Hat H, ∀ (I : Type) [Finite I]
    (V : I → Subgroup H) [∀ i, (V i).FiniteIndex],
    Common e V ∧ ∃ (U : I → Subgroup G) (f : G ≃ H), ∀ i,
      (U i).FiniteIndex ∧ (∀ x, x ∈ U i ↔ Matched e (V i) x) ∧ Preserves (U i) (V i) f

theorem compare_chains {α β : P →* MulAut A} {q : P →* D}
    (hα : ∃ v, ∀ a, α v a = a^2) (hβ : ∃ v, ∀ a, β v a = a^2) (h : Diagrams q α β) :
    ChainDiagrams (Ext α) (Ext β) := by
  obtain ⟨e,_,h⟩ := h
  refine ⟨e,?_⟩
  intro T _ V _
  obtain ⟨b,_,h⟩ := h T V
  have hc := common_of_change α β e V b h
  refine ⟨hc,?_⟩
  obtain ⟨R,_,p,p',W,_,_,_,_,hW⟩ := hc
  refine ⟨fun i => (W i).comap p,bijection α β b,?_⟩
  intro i
  have := (hW i).2.1
  exact ⟨this,fun x => ((hW i).2.2.2 x).symm,preserves hα hβ b
    (fun x => ((hW i).2.2.2 x).symm.trans ((h i).1 x))⟩

theorem chain_diagrams {E : ℕ → ℕ → Prop} {α : ℕ → P →* MulAut A}
    {q : P →* D} (h : Groups E q α) (i j : ℕ) :
    ChainDiagrams (Ext (α i)) (Ext (α j)) :=
  compare_chains (h.2.1 i).2.2.2.2.1 (h.2.1 j).2.2.2.2.1 (h.2.2 i j).1

end ProfiniteFibres.Dilation
