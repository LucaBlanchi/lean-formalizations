module

public import Matrices.FiberAverage
public import Matrices.FiberCoset

@[expose] public section


open MeasureTheory
open scoped ENNReal
namespace Matrices

theorem integral_fiber {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Submodule ℝ E}
    {μ : Measure E} {ν : Measure P} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    [SFinite μ] [SFinite ν]
    {Γ : AddSubgroup E} [Countable Γ]
    {s : Set E} {t : Set P} (hs : IsAddFundamentalDomain Γ s μ)
    (ht : IsAddFundamentalDomain (sectionGroup Γ P) t ν)
    (F : E →+ P) (hF : Measurable F) (hsur : Function.Surjective F)
    (hL : ∀ a ∈ Γ, (F a : E) ∈ Γ) {z : E} (hz : z ∈ Γ)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ν t * (∫⁻ x in s, ∑' a : {x : Γ // x.val - z ∈ P},
      f (a.val.val + (F x : E)) ∂μ) = μ s * ∫⁻ y : P, f (z + y.val) ∂ν := by
  let e := fiberCoset Γ P hz
  have : Countable (sectionGroup Γ P) := e.injective.countable
  have hg : Measurable (fun u : P => f (z + u.val)) :=
    hf.comp (measurable_const.add continuous_subtype_val.measurable)
  refine Eq.trans ?_ (fiber_average hs ht F hF hsur hL hg)
  congr 1
  apply lintegral_congr
  intro x
  rw [← e.tsum_eq]
  apply tsum_congr
  intro a
  change f ((z + (a.val : E)) + (F x : E)) = f (z + ((a.val : E) + (F x : E)))
  rw [add_assoc]
end Matrices
