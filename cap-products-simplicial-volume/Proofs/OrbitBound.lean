module

public import Proofs.OrbitPush

@[expose] public section

open scoped Simplicial ENNReal
open Finset MeasureTheory
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {D : Type u} [Ring D]
  {Γ : Type u} [Group Γ] {Ω : Type u} [MeasurableSpace Ω]
  {m n d q : ℕ}

namespace Deck.Crossed
variable {μ : Measure Ω} {G : Deck A Γ D} (P : G.Crossed μ)

theorem relaxation (b : Chains ℤ X m) (cost : SimpleFunc Ω ℤ → ℝ≥0∞) :
    G.costInf (fromInt D b) P.ι cost ≤ P.massInf b cost := by
  apply le_sInf
  rintro _ ⟨c,hc,heq,rfl⟩
  let z := P.push m c
  have hs : z.support ⊆ c.support := Finsupp.support_mapRange (hf := P.coeff.map_zero)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun x => cost (c x)) hs fun _ _ _ => bot_le)
  apply sInf_le
  refine ⟨z,P.push_cycle c hc,P.push_homologous c b heq, fun j => c j.val, fun _ => rfl, ?_⟩
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach z.support (fun x => cost (c x))

theorem support_mass (b : Chains ℤ X m) :
    P.massInf b (supportCost μ) ≤ P.massInf b (integralCost μ) := by
  apply le_sInf
  rintro _ ⟨c,hc,heq,rfl⟩
  have h : ∑ x ∈ c.support, supportCost μ (c x) ≤ ∑ x ∈ c.support, integralCost μ (c x) :=
    sum_le_sum fun x _ => support_le _ _
  refine le_trans ?_ h
  exact sInf_le ⟨c,hc,heq,rfl⟩

theorem cap_bound (b : Chains ℤ X m) (L : Dimension D) (htr : TraceLaw L μ P.ι) (ε : ℕ) :
    G.parity L (fromInt D b) ε ≤ P.massInf b (supportCost μ) :=
  (G.mass_bound _ L μ P.ι htr ε).1.trans (P.relaxation b _)

theorem measured (b : Chains ℤ X m) (h : G.Dual (fromInt D b))
    (L : Dimension D) (htr : TraceLaw L μ P.ι) :
    max (G.betti L m 0) (G.betti L m 1) ≤ P.massInf b (supportCost μ) ∧
      P.massInf b (supportCost μ) ≤ P.massInf b (integralCost μ) :=
  ⟨(G.measured_bound _ h L μ P.ι htr).1.trans (P.relaxation b _), P.support_mass b⟩

end Deck.Crossed

end
end CapVolume
