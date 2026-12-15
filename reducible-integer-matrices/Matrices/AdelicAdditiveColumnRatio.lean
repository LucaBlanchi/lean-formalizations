module

public import Matrices.AdelicAdditiveColumnMass
public import Matrices.AdelicAdditiveHaarCompare
public import Matrices.CentralizerUnimodular

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

/-- The measure obtained from the first column and stabilizer coordinates is
D^(-(2n+1)/2) times the integral primitive probability times canonical Haar. -/
theorem additive_column_ratio (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (b : Fin (n+1)) (hb : 0 ≠ b) :
    adelicColumnMeasure b (canonicalAdelicHaar K n) =
      ((adelicSqrtDiscr K)⁻¹ ^ (2*n+1) * additiveFiniteVector K (n+1) {x | localPrimitive x}) •
        canonicalAdelicHaar K (n+1) := by
  let S := Set.pi (Set.univ : Set (Fin (n+1))) (fun _ => additiveInfinityCell K)
  have hm : MeasurableSet S := MeasurableSet.univ_pi fun _ =>
    (additiveInfinityHomeomorph K).continuous.measurable
      (ZSpan.fundamentalDomain_measurableSet (mixedEmbedding.latticeBasis K))
  let f := S.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hm
  let g := additiveTest (additiveColumns (n:=n+1) f)
  have hg : Measurable g := additiveTest_measurable (additiveColumns_measurable hf)
  have he : (∫⁻ y, g y ∂canonicalAdelicHaar K (n+1)) =
      (∫⁻ x, f x ∂additiveArchVector K (n+1)) ^ (n+1) :=
    (additiveTest_lintegral (additiveColumns_measurable hf)).trans
      (additiveColumns_lintegral _ hf)
  have hv : (∫⁻ x, f x ∂additiveArchVector K (n+1)) = adelicSqrtDiscr K ^ (n+1) := by
    refine (lintegral_indicator_one hm).trans ?_
    unfold additiveArchVector S
    rw [Measure.pi_pi]
    simp [additiveArchHaar_cell]
  have hi := adelicColumnMeasure_left b hb (canonicalAdelicHaar K n)
  apply additive_haar_ratio _ _ hg
  · rw [he]
    exact additive_columns_mass b hb hf
  · rw [he,hv]
    exact pow_ne_zero _ (pow_ne_zero _ (adelicSqrtDiscr_ne_zero K))
  · rw [he,hv]
    exact ENNReal.pow_ne_top (ENNReal.pow_ne_top (adelicSqrtDiscr_ne_top K))

end
end Matrices
