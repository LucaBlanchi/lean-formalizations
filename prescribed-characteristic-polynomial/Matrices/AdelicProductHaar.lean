module

public import Matrices.MatrixProductTopology
public import Matrices.AdelicPrincipalDomain
public import Matrices.AdelicAdditiveMeasure
public import Matrices.AdelicIntegralGL
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory
open scoped ENNReal
noncomputable section

variable (K : Type*) [Field K] [NumberField K] (n : ℕ)

abbrev ArchAdelicGL := (Matrix (Fin n) (Fin n) (InfiniteAdeleRing K))ˣ

instance archAdelicGL_measurable : MeasurableSpace (ArchAdelicGL K n) := borel _
instance archAdelicGL_borel : BorelSpace (ArchAdelicGL K n) := ⟨rfl⟩

instance finiteAdelicGL_secondCountable : SecondCountableTopology (FiniteAdelicGL K n) := by
  have hM : SecondCountableTopology (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K)) := by
    change SecondCountableTopology (Fin n → Fin n → FiniteAdeleRing (𝓞 K) K)
    infer_instance
  have hO : SecondCountableTopology (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

instance finiteAdelicHaar_haar : (finiteAdelicHaar K n).IsHaarMeasure := by
  unfold finiteAdelicHaar
  infer_instance

instance finiteAdelicHaar_sigmaFinite : SigmaFinite (finiteAdelicHaar K n) := by
  unfold finiteAdelicHaar
  infer_instance

def adelicGLProduct : AdelicGL K n ≃ₜ* ArchAdelicGL K n × FiniteAdelicGL K n :=
  (Units.mapContinuousMulEquiv (matrixProductContinuousEquiv (InfiniteAdeleRing K)
    (FiniteAdeleRing (𝓞 K) K) n)).trans
      (productUnitsContinuousEquiv (Matrix (Fin n) (Fin n) (InfiniteAdeleRing K))
        (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K)))

def productAdelicHaar (μ : Measure (ArchAdelicGL K n)) : Measure (AdelicGL K n) :=
  Measure.map (adelicGLProduct K n).symm (μ.prod (finiteAdelicHaar K n))

instance productAdelicHaar_haar (μ : Measure (ArchAdelicGL K n)) [μ.IsHaarMeasure] [SFinite μ] :
    (productAdelicHaar K n μ).IsHaarMeasure := by
  unfold productAdelicHaar
  exact (adelicGLProduct K n).symm.isHaarMeasure_map _

 theorem productAdelicHaar_lintegral (μ : Measure (ArchAdelicGL K n)) [SFinite μ]
    {f : AdelicGL K n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂productAdelicHaar K n μ =
      ∫⁻ a, ∫⁻ b, f ((adelicGLProduct K n).symm (a,b)) ∂finiteAdelicHaar K n ∂μ := by
  have hm : Measurable (fun x : ArchAdelicGL K n × FiniteAdelicGL K n =>
      (adelicGLProduct K n).symm x) := (adelicGLProduct K n).symm.continuous.measurable
  calc
    ∫⁻ g, f g ∂productAdelicHaar K n μ =
        ∫⁻ z, f ((adelicGLProduct K n).symm z) ∂μ.prod (finiteAdelicHaar K n) :=
      lintegral_map hf hm
    _ = _ := lintegral_prod _ ((hf.comp hm).aemeasurable)

end
end Matrices
