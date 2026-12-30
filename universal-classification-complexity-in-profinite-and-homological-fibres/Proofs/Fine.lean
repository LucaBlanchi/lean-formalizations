module

public import Proofs.Stable
public import Proofs.JointCovers

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B : Type} [CommGroup A] [Group B] {α : B →* MulAut A}
  {j : RankFour →* A} {m n : ℕ}

variable {D E G M : Type} [Group D] [Group E] [Group G] [AddCommGroup M]
  {N k : ℕ} {U : Subgroup (Ext α)} {p : U →* D} {s : U →* E} {u : E →* D}

open CategoryTheory
variable {β : B →* MulAut A} {I : Type} [Finite I]
  {q : B →* D} {e : Hat (Ext α) ≅ Hat (Ext β)}

lemma width (V : I → Subgroup (Ext β)) [∀ i, (V i).FiniteIndex] :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ i, Wide (V i) N := by
  let R := ⨅ i, V i
  have : R.FiniteIndex := Subgroup.finiteIndex_iInf (fun _ => inferInstance)
  have hf (i : I) (x : Ext β) : x ^ scale R ∈ V i :=
    Subgroup.mem_iInf.mp (R.normalCore_le (R.normalCore.pow_index_mem x)) i
  refine ⟨scale R,scale_ne R,fun i => ⟨?_,fun b => hf _ _⟩⟩
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
  rw [powMonoidHom_apply,map_pow]; exact hf _ _

lemma fine [IsMulTorsionFree A] (h : Localized j)
    (ht : Tower.Approximates q α β e) (V : I → Subgroup (Ext β))
    [∀ i, (V i).FiniteIndex] (hn : n ≠ 0) :
    ∃ b : B ≃* B, (∀ v, q (b v) = q v) ∧
      (∀ i g, Matched e (V i) g ↔ change α β b g ∈ V i) ∧
      ∀ g h, change α β b (g*h) * (change α β b g * change α β b h)⁻¹ ∈ fibreMod β n := by
  have := finite_mod h hn
  let R := Tower.slice β (power_uniform (m:=n)) ⊤
  have hR : R.FiniteIndex := Tower.slice_finite _ _ _
  let L : Option I → Subgroup (Ext β)
    | none => R
    | some i => V i
  have : ∀ i, (L i).FiniteIndex := by
    rintro (_|i)
    · exact hR
    exact inferInstanceAs (V i).FiniteIndex
  obtain ⟨b,hb,hb'⟩ := ht _ L
  refine ⟨b,hb,fun i => (hb' (some i)).1,?_⟩
  intro g y
  rw [fibreMod_mem]
  exact ⟨by simp [change],(show _ ∈ R from R.normalCore_le ((hb' none).2 g y)).1⟩

end ProfiniteFibres.Ordinary
