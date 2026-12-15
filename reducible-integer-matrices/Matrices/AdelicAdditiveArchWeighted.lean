module

public import Matrices.AdelicAdditiveArchReindex

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix Prescribed
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem archPlaceWeight_measurable : Measurable (archPlaceWeight (K:=K) (n:=n)) := by
  apply Measurable.pow_const
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro i _
    exact (Units.continuous_val.matrix_det.norm.measurable.ennreal_ofReal).comp
      ((measurable_pi_apply i).comp measurable_fst)
  · apply Finset.measurable_prod
    intro i _
    exact ((Units.continuous_val.matrix_det.norm.measurable.ennreal_ofReal).pow_const _).comp
      ((measurable_pi_apply i).comp measurable_snd)

set_option maxHeartbeats 800000 in
theorem additiveArch_weighted {f : (Fin n → Fin n → InfiniteAdeleRing K) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ g, additiveArchDet g ^ n * f (fun i j => g.val i j) ∂archAdelicHaar K n) =
      ∫⁻ X, f X ∂additiveGrid (Fin n) (Fin n) (additiveArchHaar K) := by
  have h := (additiveArchAssemble_preserving K n).comp (archEntry_preserving K n)
  refine Eq.trans ?_ (h.lintegral_comp hf)
  refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul _ archPlaceWeight_measurable
    (hf.comp h.measurable)).symm
  refine Eq.trans ((archGLSplit K n).symm.toHomeomorph.measurableEmbedding.lintegral_map
    (μ:=archPlacesHaar K n) (fun g => additiveArchDet g ^ n * f (fun i j => g.val i j))) ?_
  apply lintegral_congr
  intro g
  have H (G : ArchAdelicGL K n) : additiveArchDet G ^ n = archPlaceWeight (archGLSplit K n G) := by
    unfold additiveArchDet archPlaceWeight
    congr 4 <;> apply Subsingleton.elim
  have HH (G : ArchAdelicGL K n) : (fun i j => G.val i j) =
      additiveArchAssemble (archEntryMap (archGLSplit K n G)) := by
    funext i j
    exact ((additiveInfinityHomeomorph K).symm_apply_apply (G.val i j)).symm
  rw [H,HH,show (archGLSplit K n) ((archGLSplit K n).symm.toHomeomorph g) = g from (archGLSplit K n).apply_symm_apply _]
  rfl

end
end Matrices
