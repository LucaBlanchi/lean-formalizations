module

public import Matrices.AdelicAdditiveFibre
public import Matrices.AdelicAdditiveSelect

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem additiveStabilizer_measurable : Measurable
    (fun z : AdelicVector K n × AdelicGL K n => additiveStabilizer z.1 z.2) := by
  let : MeasurableSpace (MatrixAdeles K (n+1)) := borel _
  have : BorelSpace (MatrixAdeles K (n+1)) := ⟨rfl⟩
  let f (z : AdelicVector K n × AdelicGL K n) := additiveStabMat z.1 z.2.val
  have hc : Continuous f := by
    apply continuous_matrix
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [f,additiveStabMat_zero,
      additiveStabMat_bottom,additiveStabMat_top,additiveStabMat_core]
    · exact continuous_const
    · exact (continuous_apply _).comp continuous_fst
    · exact continuous_const
    · exact (continuous_apply_apply _ _).comp ((Units.continuous_val (M:=MatrixAdeles K n)).comp continuous_snd)
  have he : (fun z : AdelicVector K n × AdelicGL K n => additiveStabilizer z.1 z.2) =
      additiveSelect ∘ f := by
    funext z
    apply Units.ext
    exact (additiveSelect_val (additiveStabilizer z.1 z.2).isUnit).symm
  rw [he]
  exact additiveSelectGL_measurable.comp hc.measurable

theorem additiveFibre_measurable (μ : Measure (AdelicGL K n)) [SFinite μ]
    {f : AdelicGL K (n+1) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (additiveFibre μ f) := by
  unfold additiveFibre
  apply Measurable.lintegral_prod_right
  apply Measurable.mul
  · exact (adelicImageVolume_measurable.comp measurable_snd).inv
  · apply Measurable.lintegral_prod_right
    exact hf.comp (measurable_fst.fst.mul
      (additiveStabilizer_measurable.comp (measurable_snd.prodMk measurable_fst.snd)))

end
end Matrices
