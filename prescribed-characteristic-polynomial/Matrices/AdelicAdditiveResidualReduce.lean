module

public import Matrices.AdelicAdditiveResidual

@[expose] public section

namespace Matrices
open MeasureTheory
open scoped ENNReal
noncomputable section

variable {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {Γ : AddSubgroup E} [Countable Γ] {D : Set E} {μ : Measure E}
    [μ.IsAddLeftInvariant] {f : E → ℝ≥0∞} {r : E →+ E}

def layerPeriod (Γ : AddSubgroup E) (f : E → ℝ≥0∞) (p : E) :=
  ∑' a : Γ, f (a.val+p)

theorem layerPeriod_measurable (hf : Measurable f) :
    Measurable (layerPeriod Γ f) :=
  Measurable.tsum fun a => hf.comp (measurable_const_add a.val)

omit [μ.IsAddLeftInvariant] in
theorem residualSum_reduce {U I : Type*} [MeasurableSpace U] [Countable I]
    (ν : Measure U) [SFinite ν] (hd : μ D = 1) (hr : Measurable r) (hf : Measurable f)
    (w : I → U → ℝ≥0∞) (p : I → U → E)
    (hw : ∀ i, Measurable (w i)) (hp : ∀ i, Measurable (p i))
    (h : ∀ t : E,
      (∫⁻ u, ∑' i, w i u * layerPeriod Γ f (r t + p i u) ∂ν) =
        ∫⁻ u, ∑' i, w i u * layerPeriod Γ f (p i u) ∂ν) :
    (∫⁻ u, ∑' i, w i u * layerPeriod Γ f (p i u) ∂ν) =
      ∫⁻ u, ∑' i, w i u * residualSum μ D Γ r f (p i u) ∂ν := by
  have hμ : IsFiniteMeasure (μ.restrict D) := ⟨by simp [hd]⟩
  have hg : Measurable (layerPeriod Γ f) := layerPeriod_measurable hf
  have hu (u : U) : (∫⁻ t in D, ∑' i, w i u * layerPeriod Γ f (r t + p i u) ∂μ) =
      ∑' i, w i u * residualSum μ D Γ r f (p i u) := by
    rw [lintegral_tsum (f := fun i t => w i u * layerPeriod Γ f (r t + p i u)) (fun i =>
      (measurable_const.mul (hg.comp (hr.add measurable_const))).aemeasurable)]
    apply tsum_congr
    intro i
    rw [lintegral_const_mul _ (by exact hg.comp (hr.add measurable_const))]
    rfl
  have he := lintegral_lintegral_swap (μ:=μ.restrict D) (ν:=ν)
    (f:=fun t u => ∑' i, w i u * layerPeriod Γ f (r t + p i u))
    (Measurable.tsum (fun i => ((hw i).comp measurable_snd).mul
      (hg.comp ((hr.comp measurable_fst).add ((hp i).comp measurable_snd))))).aemeasurable
  simp_rw [h,hu] at he
  rw [setLIntegral_const,hd,mul_one] at he
  exact he

theorem layerPeriod_remove {U I : Type*} [Group U] [MeasurableSpace U] [MeasurableMul₂ U] [Countable I]
    (ν : Measure U) [SFinite ν] (hD : ExactCell Γ D) (hm : MeasurableSet D)
    (hd : μ D = 1) (hr : Measurable r) (hΓ : ∀ a ∈ Γ, r a ∈ Γ) (hf : Measurable f)
    (w : I → U → ℝ≥0∞) (p : I → U → E)
    (hw : ∀ i, Measurable (w i)) (hp : ∀ i, Measurable (p i))
    (h : ∀ v : U, (∫⁻ u, ∑' i, w i (u*v) * layerPeriod Γ f (p i (u*v)) ∂ν) =
      ∫⁻ u, ∑' i, w i u * layerPeriod Γ f (p i u) ∂ν)
    (h₁ : ∀ x : E, ∃ c : U, ∀ i u, w i (u*c) = w i u ∧ p i (u*c) = r x + p i u)
    (h₂ : ∀ t : E, ∃ v : U, ∀ i u, w i (u*v) = w i u ∧ ∃ x, p i (u*v) = p i u+t+r x) :
    (∫⁻ u, ∑' i, w i u * layerPeriod Γ f (p i u) ∂ν) =
      (∫⁻ u, ∑' i, w i u ∂ν) * ∫⁻ x, f x ∂μ := by
  have H (v : U) : (∫⁻ u, ∑' i, w i (u*v) * residualSum μ D Γ r f (p i (u*v)) ∂ν) =
      ∫⁻ u, ∑' i, w i u * layerPeriod Γ f (p i u) ∂ν := by
    refine Eq.trans (Eq.symm (residualSum_reduce ν hd hr hf
      (fun i u => w i (u*v)) (fun i u => p i (u*v))
      (fun i => (hw i).comp (measurable_mul_const v)) (fun i => (hp i).comp (measurable_mul_const v)) ?_)) (h v)
    intro x
    obtain ⟨c,hc⟩ := h₁ x
    refine Eq.trans ?_ ((h (v*c)).trans (h v).symm)
    apply lintegral_congr
    intro u
    apply tsum_congr
    intro i
    rw [← mul_assoc, (hc i (u*v)).1,(hc i (u*v)).2]
  have H₀ := H 1
  simp only [mul_one] at H₀
  refine H₀.symm.trans (residualSum_remove ν hD hm hd hr hΓ hf w p hw hp ?_)
  intro t
  obtain ⟨v,hv⟩ := h₂ t
  exact ⟨fun u => u*v,(H v).trans H₀.symm,hv⟩

end
end Matrices
