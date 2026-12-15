module

public import Matrices.OrbitPeriodization
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
public import Mathlib.GroupTheory.Coset.Basic

@[expose] public section

namespace Matrices
open Set MeasureTheory Function
open scoped ENNReal
open scoped Pointwise
noncomputable section

variable {G X I : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X] {μ : Measure X}
    [SMulInvariantMeasure G X μ]

def relativeOrbitDomain (D : Set X) (r : I → G) : Set X := ⋃ i, r i • D

omit [Countable G] in
 theorem relativeOrbitDomain_measurable [Countable I] {D : Set X}
    (hD : MeasurableSet D) (r : I → G) : MeasurableSet (relativeOrbitDomain D r) :=
  MeasurableSet.iUnion fun i => (measurableEmbedding_const_smul (r i)).measurableSet_image.mpr hD

omit [Countable G] in
 theorem relative_unfolding [Countable I] {D : Set X}
    (hD : IsFundamentalDomain G D μ) (r : I → G) (hr : Function.Injective r)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in relativeOrbitDomain D r, f x ∂μ =
      ∫⁻ x in D, ∑' i : I, f (r i • x) ∂μ := by
  have hd : Pairwise (AEDisjoint μ on fun i : I => r i • D) :=
    fun i j hij => hD.aedisjoint (hr.ne hij)
  rw [relativeOrbitDomain,lintegral_iUnion₀ (fun i => hD.nullMeasurableSet_smul (r i)) hd]
  rw [lintegral_tsum (μ := μ.restrict D) (f := fun i x => f (r i • x))
    (fun i => (hf.comp (measurable_const_smul (r i))).aemeasurable)]
  apply tsum_congr
  intro i
  exact ((measurePreserving_smul (r i) μ).setLIntegral_comp_emb
    (measurableEmbedding_const_smul (r i)) f D).symm

end
end Matrices
