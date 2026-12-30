module

public import Proofs.MatchedCovers

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

open Filter CategoryTheory

variable {ι W A D : Type} [Group W] [CommGroup A] [Group D]
    (α β : W →* MulAut A) (u : Ultrafilter ι) (V : ι → W ≃* W)

def Diagrams {A P D : Type} [CommGroup A] [Group P] [Group D] (q : P →* D)
    (α β : P →* MulAut A) :=
  ∃ e : Hat (Ext α) ≅ Hat (Ext β),
    (∀ (W : Subgroup D) [W.FiniteIndex] (g : Ext α),
      Matched e (W.comap (q.comp SemidirectProduct.rightHom)) g ↔ q g.right ∈ W) ∧
    ∀ (I : Type) [Finite I] (U : I → Subgroup (Ext β)) [∀ i, (U i).FiniteIndex],
      ∃ b : P ≃* P, (∀ v, q (b v) = q v) ∧
        ∀ i, (∀ g, Matched e (U i) g ↔ change α β b g ∈ U i) ∧
          ∀ g h, change α β b (g*h) * (change α β b g * change α β b h)⁻¹ ∈ (U i).normalCore

theorem diagrams_of_agree [Group.FG W] {q : W →* D} (h : Agrees α β u V)
    (hq : ∀ i w, q (V i w) = q w) :
    Diagrams q α β := by
  let c := consistent α β u V h
  let c' := consistent _ _ _ _ (agrees_inverse α β u V h)
  let e : Hat (Ext α) ≅ Hat (Ext β) :=
    ⟨c.extend,c'.extend,c.inverse c' (by intro i x; simp [change]),
      c'.inverse c (by intro i x; simp [change])⟩
  refine ⟨e,?_,?_⟩
  · intro W _ g
    obtain ⟨i,hi⟩ := (cover c (W.comap (q.comp SemidirectProduct.rightHom))).exists
    exact (hi g).trans (show q (V i g.right) ∈ W ↔ _ from by rw [hq])
  intro I _ U _
  have hU (i : I) : ∀ᶠ j in (u : Filter ι), ∀ g k,
      change α β (V j) (g*k) * (change α β (V j) g * change α β (V j) k)⁻¹ ∈
        (U i).normalCore := by
    let N := (U i).normalCore
    let p := QuotientGroup.mk' N
    obtain ⟨φ,hφ⟩ := c _ p
    filter_upwards [hφ] with j hj g k
    apply (QuotientGroup.eq_one_iff _).mp
    change p _ = 1
    rw [map_mul,map_inv,map_mul,hj,hj,hj,map_mul,mul_inv_cancel]
  obtain ⟨j,hj,he⟩ := ((all_covers c U).and (eventually_all.mpr hU)).exists
  exact ⟨V j,hq j,fun i => ⟨hj i,he i⟩⟩

end ProfiniteFibres.Dilation
