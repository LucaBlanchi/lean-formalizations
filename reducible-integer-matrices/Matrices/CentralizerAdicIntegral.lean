module

public import Matrices.AdelicAdditiveProductWeighted
public import Matrices.CentralizerAdicHaar
public import Matrices.RestrictedChartIntegral

@[expose] public section
namespace Matrices
open MeasureTheory Set
open scoped ENNReal NNReal Classical
noncomputable section

theorem centralizer_product_domination {ι : Type*} [Fintype ι] {B : ι → Type*}
    [∀ i, MeasurableSpace (B i)] (ν : ∀ i, Measure (B i)) [∀ i, SigmaFinite (ν i)]
    (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞) {ρ : Measure (∀ i, B i)}
    (h : ∀ s : ∀ i, Set (B i), (∀ i, MeasurableSet (s i)) →
      ρ (univ.pi s) ≤ ∏ i, c i * ν i (s i)) :
    ρ ≤ (∏ i, c i) • Measure.pi ν := by
  let η (i) := (c i).toNNReal • ν i
  have he (i) (s : Set (B i)) : η i s = c i * ν i s := by
    simp only [η,Measure.smul_apply,ENNReal.smul_def,ENNReal.coe_toNNReal (hc i),smul_eq_mul]
  have heq : Measure.pi η = (∏ i, c i) • Measure.pi ν := by
    apply Measure.pi_eq
    intro s _
    rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (he i _).symm
  rw [← heq]
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.pi,toMeasure_apply _ _ hs]
  suffices ρ.toOuterMeasure ≤ OuterMeasure.pi fun i => (η i).toOuterMeasure by exact this _
  rw [OuterMeasure.le_pi]
  intro t _
  apply le_trans (measure_mono (μ:=ρ) (Set.pi_mono (fun i _ => subset_toMeasurable (ν i) (t i))))
  apply le_trans (h _ (fun i => measurableSet_toMeasurable _ _))
  apply le_of_eq
  exact Finset.prod_congr rfl fun i _ => (congrArg (c i * ·) (measure_toMeasurable (μ:=ν i) (t i))).trans (he i _).symm

theorem centralizer_weighted_pi {ι : Type*} [Fintype ι] {A B : ι → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]
    (μ : ∀ i, Measure (A i)) (ν : ∀ i, Measure (B i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞)
    (e : ∀ i, A i → B i) (w : ∀ i, A i → ℝ≥0∞)
    (he : ∀ i, Measurable (e i)) (hw : ∀ i, Measurable (w i))
    (hh : ∀ i, ∀ f : B i → ℝ≥0∞, Measurable f →
      (∫⁻ x, w i x * f (e i x) ∂μ i) ≤ c i * ∫⁻ y, f y ∂ν i)
    (φ : (∀ i, B i) → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ x : ∀ i, A i, (∏ i, w i (x i)) * φ (fun i => e i (x i)) ∂Measure.pi μ) ≤
      (∏ i, c i) * ∫⁻ y, φ y ∂Measure.pi ν := by
  let E := fun x : ∀ i, A i => fun i => e i (x i)
  let W := fun x : ∀ i, A i => ∏ i, w i (x i)
  have hm : Measurable E := Measurable.of_eval fun i => (he i).comp (measurable_pi_apply i)
  have hW : Measurable W := Finset.measurable_prod _ fun i _ => (hw i).comp (measurable_pi_apply i)
  have hf : Measurable (fun x => φ (E x)) := hφ.comp hm
  change (∫⁻ x, (W * (fun z => φ (E z))) x ∂Measure.pi μ) ≤ _
  rw [← lintegral_withDensity_eq_lintegral_mul _ hW hf,←lintegral_map hφ hm,← smul_eq_mul (∏ i,c i),← lintegral_smul_measure]
  apply lintegral_mono' _ le_rfl
  apply centralizer_product_domination ν c hc
  intro s hs
  have hS := MeasurableSet.univ_pi hs
  rw [Measure.map_apply hm hS,withDensity_apply _ (hm hS),← lintegral_indicator (hm hS)]
  let F (i : ι) (x : A i) := w i x * (s i).indicator (fun _ => (1:ℝ≥0∞)) (e i x)
  have heq : ∀ x : ∀ i, A i, (E ⁻¹' Set.pi Set.univ s).indicator W x = ∏ i, F i (x i) := by
    intro x
    by_cases h : ∀ i, e i (x i) ∈ s i
    · rw [Set.indicator_of_mem (show x ∈ E ⁻¹' Set.pi Set.univ s from fun i _ => h i)]
      simp [F,h,W]
    · obtain ⟨i,hi⟩ := not_forall.mp h
      rw [Set.indicator_of_notMem (show x ∉ E ⁻¹' Set.pi Set.univ s from fun hx => hi (hx i (Set.mem_univ _)))]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [F,hi])).symm
  have hfm (i : ι) : Measurable (F i) :=
    (hw i).mul ((measurable_const.indicator (hs i)).comp (he i))
  simp_rw [heq]
  rw [additive_lintegral_pi F hfm]
  apply Finset.prod_le_prod
  intro i _
  exact (hh i _ (measurable_const.indicator (hs i))).trans_eq
    (congrArg (c i * ·) (lintegral_indicator_one (hs i)))

end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain Topology Filter MeasureTheory Set Matrix
open scoped Classical ENNReal
noncomputable section

variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
attribute [local instance] centralizerPlaces_countable centralizersCylinderSubgroup_borel
  centralizersCylinderSubgroup_secondCountable centralizersCylinderTail_borel
  centralizer_matrix_borel centralizer_matrix_lc centralizer_matrix_sc

abbrev CentralizerPlacesMatrix (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  ∀ v : S, Matrix (Fin n) (Fin n) (v.val.adicCompletion K)

def centralizerAdicWeight (v : HeightOneSpectrum (𝓞 K)) (g : CentralizerGL K n v) : ℝ≥0∞ :=
  ENNReal.ofReal (localAdicModule K v (GeneralLinearGroup.det g))^n

theorem centralizerAdicWeight_measurable (v : HeightOneSpectrum (𝓞 K)) :
    Measurable (centralizerAdicWeight K n v) := by
  have hd : Continuous (GeneralLinearGroup.det (n:=Fin n) (R:=v.adicCompletion K)) :=
    Units.isEmbedding_val₀.continuous_iff.mpr Units.continuous_val.matrix_det
  exact ((localAdicModule_continuous K v).comp hd).measurable.ennreal_ofReal.pow_const n

def centralizerPlacesGrid (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Measure (CentralizerPlacesMatrix K n S) :=
  Measure.pi (fun v : S => centralizerGrid (localAdditiveHaar K v.val) n)

def centralizerPlacesWeight (S : Finset (HeightOneSpectrum (𝓞 K)))
    (φ : CentralizerPlacesMatrix K n S → ℝ≥0∞) (x : ∀ v : S, CentralizerGL K n v.val) :=
  (∏ v : S, centralizerAdicWeight K n v.val (x v)) * φ (fun i => (x i).val)

theorem centralizerPlacesWeight_measurable (S : Finset (HeightOneSpectrum (𝓞 K)))
    {φ : CentralizerPlacesMatrix K n S → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable (centralizerPlacesWeight K n S φ) :=
  (Finset.measurable_prod _ fun i _ =>
    (centralizerAdicWeight_measurable K n i.val).comp (measurable_pi_apply i)).mul
    (hφ.comp (Measurable.of_eval fun i => Units.continuous_val.measurable.comp (measurable_pi_apply i)))

theorem centralizerPlacesWeight_bound (S : Finset (HeightOneSpectrum (𝓞 K)))
    {φ : CentralizerPlacesMatrix K n S → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, centralizerPlacesWeight K n S φ x ∂Measure.pi (fun v : S => centralizerAdicHaar K n v.val) ≤
      (∏ v : S, localResidueCorrection v.val.asIdeal.absNorm ^ n) *
        ∫⁻ y, φ y ∂centralizerPlacesGrid K n S := by
  apply centralizer_weighted_pi (fun v : S => centralizerAdicHaar K n v.val)
    (fun v : S => centralizerGrid (localAdditiveHaar K v.val) n)
    (fun v : S => localResidueCorrection v.val.asIdeal.absNorm ^ n) _
    (fun _ => Units.val) (fun v : S => centralizerAdicWeight K n v.val)
    (fun _ => Units.continuous_val.measurable)
    (fun v => centralizerAdicWeight_measurable K n v.val)
    (fun v => centralizerAdicHaar_integral_le K n v.val) φ hφ
  intro v
  rw [centralizer_correction_eq _ (additiveNorm_gt v.val)]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

end
end Matrices
namespace Matrices
open NumberField IsDedekindDomain Topology Filter MeasureTheory Set Matrix
open scoped Classical ENNReal
noncomputable section

variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
attribute [local instance] centralizerPlaces_countable centralizersCylinderSubgroup_borel
  centralizersCylinderSubgroup_secondCountable centralizersCylinderTail_borel
  centralizer_matrix_borel centralizer_matrix_lc centralizer_matrix_sc

def centralizerTruncated (S : Finset (HeightOneSpectrum (𝓞 K)))
    (φ : CentralizerPlacesMatrix K n S → ℝ≥0∞) (x : RestrictedCentralizer K n) : ℝ≥0∞ :=
  {g : RestrictedCentralizer K n | ∀ v ∉ S, g v ∈ centralizerAdicCompact K n v}.indicator
    (fun g => centralizerPlacesWeight K n S φ (fun i => g i.val)) x

theorem centralizerTruncated_bound (S : Finset (HeightOneSpectrum (𝓞 K)))
    {φ : CentralizerPlacesMatrix K n S → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, centralizerTruncated K n S φ x ∂centralizerRPHaar K n ≤
      (∏ v : S, localResidueCorrection v.val.asIdeal.absNorm ^ n) *
        ∫⁻ y, φ y ∂centralizerPlacesGrid K n S := by
  let G := fun v => CentralizerGL K n v
  let U := centralizerAdicCompact K n
  have hK := fun v : HeightOneSpectrum (𝓞 K) => (centralizerAdic_compact_open K n v).2
  rw [restricted_chart_integral G U S hK
    (centralizerRPHaar K n) (centralizerTruncated K n S φ) (by
      intro g hg
      apply Set.indicator_of_notMem
      intro h
      obtain ⟨v,hv,hn⟩ := hg
      exact hn (h v hv)),centralizerRP_cylinder]
  have hc (z : (∀ v : S, G v.val) × RestrictedTail G U S) :
      centralizerTruncated K n S φ (restrictedProductChart G U S z) =
       centralizerPlacesWeight K n S φ z.1 := by
    have hz := (restrictedProductChart_range G U S _).mp ⟨z,rfl⟩
    rw [centralizerTruncated,Set.indicator_of_mem (show restrictedProductChart G U S z ∈ {g : RestrictedCentralizer K n | ∀ v ∉ S, g v ∈ centralizerAdicCompact K n v} from hz)]
    congr 1
    funext v
    rw [restrictedProductChart_apply,dite_eq_left v.property]
  simp_rw [hc]
  have hf := centralizerPlacesWeight_measurable K n S hφ
  rw [lintegral_prod _ (by exact (hf.comp measurable_fst).aemeasurable)]
  simp only [lintegral_const,measure_univ,mul_one]
  exact centralizerPlacesWeight_bound K n S hφ

end
end Matrices
