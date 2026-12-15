module

public import Matrices.CentralizerFiniteOne
public import Matrices.CentralizerMeanBound
public import Matrices.AdelicAdditiveArchWeighted

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped ENNReal NNReal Classical
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

def centralizerArchBox : Set (InfiniteAdeleRing K) :=
  additiveInfinityHomeomorph K ⁻¹' convexBodyLT K (fun _ => 2 * additiveRadius K)

def centralizerArchGrid : Set (Fin 1 → Fin 1 → InfiniteAdeleRing K) :=
  Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => centralizerArchBox K))

def centralizerArchWeight (x : ArchAdelicGL K 1) : ℝ≥0∞ :=
  additiveArchDet x ^ 1 * (centralizerArchGrid K).indicator (fun _ => 1) (fun i j => x.val i j)

theorem centralizerArchWeight_integral :
    ∫⁻ x, centralizerArchWeight K x ∂archAdelicHaar K 1 ≤
      adelicSqrtDiscr K * 2^(3*Module.finrank ℚ K+1) := by
  have hm : MeasurableSet (centralizerArchGrid K) := by
    refine MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => ?_
    exact (additiveInfinityHomeomorph K).continuous.measurable
      (additiveBox_arch_open K _).measurableSet
  have he : additiveGrid (Fin 1) (Fin 1) (additiveArchHaar K) (centralizerArchGrid K) =
      additiveArchHaar K (centralizerArchBox K) := by
    unfold additiveGrid centralizerArchGrid
    rw [Measure.pi_pi]
    simp [Measure.pi_pi]
  unfold centralizerArchWeight
  rw [additiveArch_weighted (n:=1) (K:=K) (f:=(centralizerArchGrid K).indicator (fun _ => 1))
      (measurable_const.indicator hm),lintegral_indicator hm,lintegral_one,Measure.restrict_apply_univ,he]
  have h := (additiveAdeleHaar_rectangle (𝓞 K) K (centralizerArchBox K)
    (Set.range (additiveIntegralMap (𝓞 K) K))).ge.trans (centralizer_arch_bound K)
  rw [additiveFiniteHaar_integral,mul_one] at h
  apply le_trans _ (mul_le_mul_right h (adelicSqrtDiscr K))
  rw [←mul_assoc,ENNReal.mul_inv_cancel (adelicSqrtDiscr_ne_zero K)
    (adelicSqrtDiscr_ne_top K),one_mul]

theorem centralizerArchWeight_finite (x : ArchAdelicGL K 1) :
    centralizerArchWeight K x ≠ ∞ := by
  unfold centralizerArchWeight
  apply ENNReal.mul_ne_top
  · rw [pow_one]
    unfold additiveArchDet
    exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
      (ENNReal.prod_ne_top fun _ _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  · simp [Set.indicator]
    split <;> simp

theorem centralizerShort_majorant {X : ℝ}
    (hX : 2^(Module.finrank ℚ K+1)*adelicSqrtDiscr K ≤ ENNReal.ofReal X) (g : AdelicGL K 1) :
    (centralizerShort K).indicator (fun _ => (1:ℝ≥0∞)) g ≤
      centralizerArchWeight K (adelicGLProduct K 1 g).1 *
      centralizerFiniteWeight (centralizerPlaces K X) (adelicGLProduct K 1 g).2 := by
  by_cases hg : g ∈ centralizerShort K
  · have hs (v) (hv : v ∉ centralizerPlaces K X) :
        additiveGLAt 1 (.inr v) g ∈ additiveTail 1 (.inr v) := by
      rw [mem_centralizerPlaces,not_le] at hv
      apply centralizer_short_tail_prime hg
      exact hX.trans_lt (by
        rw [←ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast (centralizer_residue_prime v).pos)).mpr hv)
    have hf : (adelicGLProduct K 1 g).2 ∈ centralizerFiniteSupport (centralizerPlaces K X) :=
      ⟨additive_finite_membership.mp hg.1.2,fun v hv => (hs v hv).2 0 0⟩
    have ha : (fun i j => (adelicGLProduct K 1 g).1.val i j) ∈ centralizerArchGrid K := by
      intro i _ j _
      rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
      exact hg.1.1
    unfold centralizerArchWeight centralizerFiniteWeight
    rw [Set.indicator_of_mem hg,Set.indicator_of_mem hf,Set.indicator_of_mem ha,pow_one,mul_one]
    apply (show (1:ℝ≥0∞) ≤ ENNReal.ofReal (adelicAdditiveModule g) from
      by simpa using ENNReal.ofReal_le_ofReal hg.2.1).trans
    rw [centralizer_product_ennreal g _ hs]
    apply le_of_eq
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    have hd : centralizerEvalUnit v (GeneralLinearGroup.det g) =
        centralizerFiniteCoord (adelicGLProduct K 1 g).2 v := by
      apply Units.ext
      change g.val.det.2 v = (g.val 0 0).2 v
      rw [det_fin_one]
    rw [hd]
  rw [Set.indicator_of_notMem hg]
  exact bot_le

theorem centralizer_w1 {X : ℝ}
    (hX : 2^(Module.finrank ℚ K+1)*adelicSqrtDiscr K ≤ ENNReal.ofReal X)
    (hS : CentralizerFiniteBound (centralizerPlaces K X)) :
    centralizerW K 1 ≤ adelicSqrtDiscr K * 2^(3*Module.finrank ℚ K+1) *
      ∏ v ∈ centralizerPlaces K X, localResidueCorrection v.asIdeal.absNorm := by
  let S := centralizerPlaces K X
  have ht : ∏ v ∈ S, localResidueCorrection v.asIdeal.absNorm ≠ ∞ := by
    refine ENNReal.prod_ne_top fun v _ => ?_
    rw [centralizer_correction_eq _ (additiveNorm_gt v)]
    exact ENNReal.ofReal_ne_top
  apply (centralizer_one_short K (canonicalAdelicHaar K 1)).trans
  let f := (centralizerShort K).indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator (centralizerShort_measurable K)
  have he : canonicalAdelicHaar K 1 (centralizerShort K) =
      ∫⁻ g, f g ∂canonicalAdelicHaar K 1 := by
    unfold f
    rw [lintegral_indicator (centralizerShort_measurable K),lintegral_one,
      Measure.restrict_apply_univ]
  rw [he,canonicalAdelicHaar,productAdelicHaar_lintegral K 1 _ hf]
  apply le_trans _ (mul_le_mul_left (centralizerArchWeight_integral K) _)
  rw [← lintegral_mul_const' _ (centralizerArchWeight K) ht]
  apply lintegral_mono
  intro x
  apply le_trans _ (mul_le_mul_right hS _)
  rw [← lintegral_const_mul' _ _ (centralizerArchWeight_finite K x)]
  apply lintegral_mono
  intro y
  have hh := centralizerShort_majorant K hX ((adelicGLProduct K 1).symm (x,y))
  rw [(adelicGLProduct K 1).apply_symm_apply] at hh
  exact hh

end
end Matrices
namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix Filter
open scoped ENNReal NNReal Classical
noncomputable section

universe u

theorem centralizer_unit_eventually :
    ∀ᶠ X : ℝ in atTop, ∀ (K : Type u) [Field K] [NumberField K]
      (n : ℕ), 2^(Module.finrank ℚ K+1)*adelicSqrtDiscr K ≤ ENNReal.ofReal X →
      CentralizerFiniteBound (centralizerPlaces K X) →
      centralizerW K (n+1) ≤ centralizerConstant (Module.finrank ℚ K) n *
        2^(3*Module.finrank ℚ K+1) * ENNReal.ofReal ((2*Real.log X)^(6*Module.finrank ℚ K)) *
          adelicSqrtDiscr K ^ ((n+1)^2) := by
  filter_upwards [centralizer_correction_eventually.{u}] with X hX
  intro K _ _ n hD hS
  have he := (centralizer_w1 K hD hS).trans (mul_le_mul_right (hX K _
    (fun v hv => (mem_centralizerPlaces v X).mp hv)) _)
  apply (centralizer_iterate K n).trans
  apply (mul_le_mul_right he _).trans
  have hp : (n+1)^2 = ((n+1)^2 - 1) + 1 := (Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by omega))).symm
  conv_rhs => rhs; rw [hp,pow_succ]
  exact le_of_eq (by ring)
theorem centralizer_band_eventually {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∀ᶠ T : ℝ in atTop, ∀ (K : Type u) [Field K] [NumberField K]
      (n : ℕ), 2^(Module.finrank ℚ K+1)*adelicSqrtDiscr K ≤ ENNReal.ofReal (T^A) →
      CentralizerFiniteBound (centralizerPlaces K (T^A)) →
      canonicalAdelicHaar K (n+1) (centralizerCell K (n+1) ∩
        {g | adelicAdditiveModule g ∈ Set.Icc (T^(-B)) (T^B)}) ≤
      ENNReal.ofReal ((2*B+1)/Real.log 2 * Real.log T) *
        (centralizerConstant (Module.finrank ℚ K) n * 2^(3*Module.finrank ℚ K+1) *
          ENNReal.ofReal ((2*A*Real.log T)^(6*Module.finrank ℚ K)) *
          adelicSqrtDiscr K ^ ((n+1)^2)) := by
  filter_upwards [(tendsto_rpow_atTop hA).eventually centralizer_correction_eventually.{u},
    eventually_ge_atTop (2:ℝ)] with T hX hT
  intro K _ _ n hD hS
  have he := (centralizer_w1 K hD hS).trans (mul_le_mul_right (hX K _
    (fun v hv => (mem_centralizerPlaces v _).mp hv)) _)
  rw [Real.log_rpow (by linarith : 0 < T),←mul_assoc (2:ℝ)] at he
  apply (centralizer_mean_bound K n hT hB).trans
  apply mul_le_mul_right
  apply (mul_le_mul_right he _).trans
  have hp : (n+1)^2 = ((n+1)^2 - 1) + 1 := (Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by omega))).symm
  conv_rhs => rhs; rw [hp,pow_succ]
  exact le_of_eq (by ring)
end
end Matrices
