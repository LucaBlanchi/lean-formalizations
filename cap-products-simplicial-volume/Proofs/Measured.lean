module

public import Proofs.MeasuredDefs

@[expose] public section

open scoped Simplicial ENNReal
open Finset MeasureTheory
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {D : Type u} [Ring D]
  {Γ : Type u} [Group Γ] {Ω : Type u} [MeasurableSpace Ω]
  {m n d q : ℕ}

namespace Deck
variable (G : Deck A Γ D)

theorem projection_ideal (ι : SimpleFunc Ω ℝ →+* D) (f : SimpleFunc Ω ℤ) :
    D ∙ ι (realCoeff f) = D ∙ ι (projector f) := by
  apply le_antisymm <;> rw [Submodule.span_singleton_le_iff_mem,
    Submodule.mem_span_singleton]
  · refine ⟨ι (realCoeff f), ?_⟩
    rw [smul_eq_mul, ← map_mul]
    apply congrArg ι
    ext x
    by_cases h : f x = 0 <;> simp [realCoeff, projector, h]
  · refine ⟨ι ((realCoeff f)⁻¹), ?_⟩
    rw [smul_eq_mul, ← map_mul]
    apply congrArg ι
    ext x
    by_cases h : f x = 0 <;> simp [realCoeff, projector, h]

theorem support_le (μ : Measure Ω) (f : SimpleFunc Ω ℤ) :
    supportCost μ f ≤ integralCost μ f := by
  have hm : MeasurableSet {x | f x ≠ 0} := (f.measurableSet_fiber 0).compl
  unfold supportCost integralCost
  rw [← lintegral_indicator_one hm]
  apply lintegral_mono
  intro x
  by_cases h : f x = 0
  · simp [Set.indicator, h]
  · simp only [Set.indicator, Set.mem_ofPred, h, ne_eq, not_false_eq_true,
      ite_true, Pi.one_apply]
    exact_mod_cast Int.natAbs_pos.mpr h

theorem mass_bound (b : Ch D X m) (L : Dimension D) (μ : Measure Ω)
    (ι : SimpleFunc Ω ℝ →+* D) (htr : TraceLaw L μ ι) (ε : ℕ) :
    G.parity L b ε ≤ G.costInf b ι (supportCost μ) ∧
      G.costInf b ι (supportCost μ) ≤ G.costInf b ι (integralCost μ) := by
  constructor
  · apply le_sInf
    rintro _ ⟨c,hc,heq,f,hf,rfl⟩
    refine le_trans (G.dimension_bound L b c hc heq ε) ?_
    apply le_of_eq
    refine sum_congr rfl fun j _ => ?_
    rw [hf j, projection_ideal ι, htr]
    rfl
  · apply le_sInf
    rintro _ ⟨c,hc,heq,f,hf,rfl⟩
    have h : ∑ j : c.support, supportCost μ (f j) ≤ ∑ j : c.support, integralCost μ (f j) :=
      sum_le_sum fun j _ => support_le _ _
    exact le_trans (sInf_le (show _ ∈ {r | ∃ z : Ch D X m, G.isCycle z ∧ G.homologous z b ∧
      ∃ g : z.support → SimpleFunc Ω ℤ, (∀ j : z.support, z j = ι (realCoeff (g j))) ∧
        ∑ j : z.support, supportCost μ (g j) = r} from ⟨c,hc,heq,f,hf,rfl⟩)) h

theorem betti_le (b : Ch D X m) (h : G.Dual b) (L : Dimension D) (ε : ℕ) :
    G.betti L m ε ≤ G.parity L b ε := by
  refine sum_le_sum fun d hd => ?_
  let p := G.cap b d
  have hker : p.ker ≤ G.cob d :=
    fun a ha => h d (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1)) a ha
  have hk : p.ker ≤ (G.cob d).mkQ.ker := by rwa [Submodule.ker_mkQ]
  let g := p.ker.liftQ (G.cob d).mkQ hk
  let f := g.comp (LinearMap.quotKerEquivRange p).symm.toLinearMap
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := (G.cob d).mkQ_surjective y
    exact ⟨p.ker.mkQ x, rfl⟩
  exact L.decreases f (hg.comp (LinearMap.quotKerEquivRange p).symm.surjective)

theorem measured_bound (b : Ch D X m) (h : G.Dual b) (L : Dimension D)
    (μ : Measure Ω) (ι : SimpleFunc Ω ℝ →+* D) (htr : TraceLaw L μ ι) :
    max (G.betti L m 0) (G.betti L m 1) ≤ G.costInf b ι (supportCost μ) ∧
      G.costInf b ι (supportCost μ) ≤ G.costInf b ι (integralCost μ) :=
  ⟨max_le ((G.betti_le b h L 0).trans (G.mass_bound b L μ ι htr 0).1)
          ((G.betti_le b h L 1).trans (G.mass_bound b L μ ι htr 1).1),
    (G.mass_bound b L μ ι htr 0).2⟩

end Deck

end
end CapVolume
