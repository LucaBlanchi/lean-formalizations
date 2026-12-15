module

public import Matrices.CentralizerAdicIntegral
public import Matrices.CentralizerSquareBand
public import Matrices.CentralizerProduct
public import Matrices.CentralizerEuler
public import Matrices.AdelicAdditiveArchWeighted

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain Topology Filter MeasureTheory Set Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
attribute [local instance] centralizerPlaces_countable centralizer_matrix_borel
  centralizer_matrix_lc centralizer_matrix_sc

theorem centralizerFinite_det (g : AdelicGL K n) (v : HeightOneSpectrum (𝓞 K)) :
    centralizerEvalUnit v (GeneralLinearGroup.det g) =
      GeneralLinearGroup.det ((centralizerRestricted K n (adelicGLProduct K n g).2) v) := by
  apply Units.ext
  exact (additiveEval (K:=K) (.inr v)).map_det g.val

theorem centralizerTail_measurable (X : ℝ) :
    MeasurableSet (centralizerTail K n X) := by
  unfold centralizerTail
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ => ?_
  have h := (centralizerRestricted K n).continuous.comp
    (continuous_snd.comp (adelicGLProduct K n).continuous)
  exact (centralizerAdic_compact_open K n v).2.measurableSet.preimage
    ((RestrictedProduct.continuous_eval v).comp h).measurable

abbrev CentralizerFullGrid (K : Type*) [Field K] [NumberField K] (n : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  (Fin n → Fin n → InfiniteAdeleRing K) × CentralizerPlacesMatrix K n S

def centralizerEntries (S : Finset (HeightOneSpectrum (𝓞 K))) (g : AdelicGL K n) :
    CentralizerFullGrid K n S :=
  (fun i j => (g.val i j).1,fun v => (centralizerRestricted K n (adelicGLProduct K n g).2 v.val).val)

theorem centralizerSquare_majorant {X : ℝ} {φ : AdelicGL K n → ℝ≥0∞}
    {f : CentralizerFullGrid K n (centralizerPlaces K X) → ℝ≥0∞}
    (hdom : ∀ g ∈ centralizerTail K n X, φ g ≤ f (centralizerEntries _ g))
    (g : AdelicGL K n) :
    (centralizerTail K n X).indicator (fun z => ENNReal.ofReal (adelicAdditiveModule z)^n * φ z) g ≤
      additiveArchDet (adelicGLProduct K n g).1 ^ n *
        centralizerTruncated K n (centralizerPlaces K X)
          (fun z => f (fun i j => (adelicGLProduct K n g).1.val i j,z))
          (centralizerRestricted K n (adelicGLProduct K n g).2) := by
  by_cases hg : g ∈ centralizerTail K n X
  · let S := centralizerPlaces K X
    have hs (v) (hv : v ∉ S) : additiveGLAt n (.inr v) g ∈ additiveTail n (.inr v) := by
      apply hg v
      exact not_le.mp (fun h => hv ((mem_centralizerPlaces v X).mpr h))
    have hr : centralizerRestricted K n (adelicGLProduct K n g).2 ∈
        {z : RestrictedCentralizer K n | ∀ v ∉ S, z v ∈ centralizerAdicCompact K n v} := hs
    rw [Set.indicator_of_mem hg,centralizerTruncated,Set.indicator_of_mem hr,
      centralizer_product_ennreal g S hs,mul_pow,mul_assoc]
    apply mul_le_mul_right
    unfold centralizerPlacesWeight centralizerAdicWeight
    rw [← Finset.prod_pow,← Finset.prod_coe_sort S]
    simp_rw [centralizerFinite_det]
    exact mul_le_mul_right (hdom g hg) _
  rw [Set.indicator_of_notMem hg]
  exact bot_le

end
end Matrices
namespace Matrices
open NumberField IsDedekindDomain Topology Filter MeasureTheory Set Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
attribute [local instance] centralizerPlaces_countable centralizer_matrix_borel
  centralizer_matrix_lc centralizer_matrix_sc

def centralizerFullGridHaar (K : Type*) [Field K] [NumberField K] (n : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 K))) : Measure (CentralizerFullGrid K n S) :=
  (additiveGrid (Fin n) (Fin n) (additiveArchHaar K)).prod (centralizerPlacesGrid K n S)

set_option maxHeartbeats 800000 in
theorem centralizerSquare_integral {X : ℝ} {φ : AdelicGL K n → ℝ≥0∞}
    {f : CentralizerFullGrid K n (centralizerPlaces K X) → ℝ≥0∞}
    (hφ : Measurable φ) (hf : Measurable f)
    (hdom : ∀ g ∈ centralizerTail K n X, φ g ≤ f (centralizerEntries _ g)) :
    ∫⁻ g in centralizerTail K n X, ENNReal.ofReal (adelicAdditiveModule g)^n * φ g
        ∂canonicalAdelicHaar K n ≤
      (∫⁻ z, f z ∂centralizerFullGridHaar K n (centralizerPlaces K X)) *
       (∏ v : centralizerPlaces K X, localResidueCorrection v.val.asIdeal.absNorm ^ n) := by
  let S := centralizerPlaces K X
  have : SigmaFinite (centralizerPlacesGrid K n S) := by
    unfold centralizerPlacesGrid
    infer_instance
  let F : (Fin n → Fin n → InfiniteAdeleRing K) → ℝ≥0∞ :=
    fun a => ∫⁻ z, f (a,z) ∂centralizerPlacesGrid K n S
  have hF : Measurable F := hf.lintegral_prod_right'
  have ht : ∏ v : S, localResidueCorrection v.val.asIdeal.absNorm ^ n ≠ ∞ := by
    refine ENNReal.prod_ne_top fun v _ => ENNReal.pow_ne_top ?_
    rw [centralizer_correction_eq _ (additiveNorm_gt v.val)]
    exact ENNReal.ofReal_ne_top
  have htail := centralizerTail_measurable (K:=K) (n:=n) X
  let p := (centralizerTail K n X).indicator (fun z => ENNReal.ofReal (adelicAdditiveModule z)^n * φ z)
  have hp : Measurable p :=
    ((adelicAdditiveModule_measurable.ennreal_ofReal.pow_const n).mul hφ).indicator htail
  rw [←lintegral_indicator htail,canonicalAdelicHaar,productAdelicHaar_lintegral K n _ hp,
    centralizerFullGridHaar,lintegral_prod _ hf.aemeasurable,←additiveArch_weighted hF,
    ←lintegral_mul_const' _ _ ht]
  apply lintegral_mono
  intro a
  let f' := fun z => f (fun i j => a.val i j,z)
  have ha : additiveArchDet a ^ n ≠ ∞ := by
    apply ENNReal.pow_ne_top
    unfold additiveArchDet
    exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
      (ENNReal.prod_ne_top fun _ _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hf' : Measurable f' := hf.comp (measurable_const.prodMk measurable_id)
  dsimp only
  rw [mul_assoc,mul_comm (F _)]
  apply le_trans _ (mul_le_mul_right (centralizerTruncated_bound K n S hf') _)
  have hEmbed : MeasurableEmbedding (centralizerRestricted K n) := (centralizerRestricted K n).toHomeomorph.measurableEmbedding
  rw [←lintegral_const_mul' _ _ ha,centralizerRPHaar,
    hEmbed.lintegral_map]
  apply lintegral_mono
  intro y
  have H := centralizerSquare_majorant hdom ((adelicGLProduct K n).symm (a,y))
  rw [(adelicGLProduct K n).apply_symm_apply] at H
  exact H

end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain Topology Filter MeasureTheory Set Matrix
open scoped Classical ENNReal
noncomputable section

universe u

/-- A square mean with joint densities at the retained places. No independence
is required between the coordinates over the same rational prime. -/
theorem centralizer_square_eventually {L : ℝ} (hL : 0 < L) :
    ∀ᶠ T : ℝ in atTop, ∀ (K : Type u) [Field K] [NumberField K]
      (n : ℕ) (h : AdelicGL K n) (A B C : ℝ),
      max C (C*(n*Module.finrank ℚ K:ℕ)+A+2*B) ≤ L →
      adelicAdditiveModule h ≤ T^B →
      ∀ (φ : AdelicGL K n → ℝ≥0∞)
        (f : CentralizerFullGrid K n (centralizerPlaces K (T^L)) → ℝ≥0∞),
      Measurable φ → Measurable f →
      (∀ g, φ g ≠ 0 → CentralizerSupport g T A C) →
      (∀ g ∈ centralizerTail K n (T^L), φ g ≤ f (centralizerEntries _ g)) →
      (∫⁻ z, f z ∂centralizerFullGridHaar K n (centralizerPlaces K (T^L))) ≤
        adelicSqrtDiscr K ^ (n^2) →
    ∫⁻ g in centralizerCell K n ∩ {g | adelicAdditiveModule g ∈ Set.Icc (T^(-B)) (T^B)},
       ENNReal.ofReal (adelicAdditiveModule g / adelicAdditiveModule h)^n *
         (∑' z : GL (Fin n) K, φ (g * principalGLMap (𝓞 K) K n z * h⁻¹)) ∂canonicalAdelicHaar K n ≤
      adelicSqrtDiscr K ^ (n^2) * ENNReal.ofReal ((2*L*Real.log T)^(6*Module.finrank ℚ K*n)) := by
  filter_upwards [(tendsto_rpow_atTop hL).eventually centralizer_correction_eventually.{u},
    eventually_ge_atTop (1:ℝ)] with T hX hT
  intro K _ _ n h A B C hL' hh φ f hφ hf hs hd hi
  apply (centralizer_square_band (canonicalAdelicHaar K n) h hT hh hφ hs).trans
  apply le_trans _ ((centralizerSquare_integral hφ hf hd).trans ?_)
  · apply lintegral_mono_set
    intro g hg v hv
    exact hg v ((Real.rpow_le_rpow_of_exponent_le hT hL').trans_lt hv)
  apply (mul_le_mul_left hi _).trans
  apply mul_le_mul_right
  have he := hX K (centralizerPlaces K (T^L)) (fun v hv => (mem_centralizerPlaces v _).mp hv)
  rw [Real.log_rpow (by linarith : 0 < T),←mul_assoc (2:ℝ)] at he
  rw [Finset.prod_pow,Finset.prod_coe_sort _ (fun v : HeightOneSpectrum (𝓞 K) =>
    localResidueCorrection v.asIdeal.absNorm),pow_mul,
    ENNReal.ofReal_pow (by have := Real.log_nonneg hT; positivity)]
  exact pow_le_pow_left' he n

end
end Matrices
