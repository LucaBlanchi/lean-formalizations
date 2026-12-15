module

public import Matrices.AdelicAdditiveShort
public import Matrices.CentralizerVolume
public import Matrices.AdelicCanonicalHaar
public import Matrices.AdelicAdditivePacking
public import Matrices.AdelicAdditiveTail

@[expose] public section

namespace Matrices
open Set MeasureTheory NumberField Matrix IsDedekindDomain
open scoped ENNReal NNReal
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

def centralizerShort : Set (AdelicGL K 1) :=
  {g | g.val 0 0 ∈ additiveBox K (2 * additiveRadius K) ∧
    1 ≤ adelicAdditiveModule g ∧ adelicAdditiveModule g < 2}

theorem centralizerShort_measurable : MeasurableSet (centralizerShort K) := by
  have hh : Continuous (fun g : AdelicGL K 1 => g.val 0 0) :=
    (continuous_apply_apply 0 0).comp (Units.continuous_val (M := MatrixAdeles K 1))
  exact (hh.measurable (additiveBox_measurable K _)).inter (adelicAdditiveModule_band 1 2)

theorem centralizerShort_translate (g : AdelicGL K 1)
    (h : 1 ≤ adelicAdditiveModule g ∧ adelicAdditiveModule g < 2) :
    ∃ γ : principalGL (𝓞 K) K 1, γ • g ∈ centralizerShort K := by
  obtain ⟨a,ha,hv⟩ := adelic_short_vector (by decide : 0 < 1) g h.2
  have hn : a 0 ≠ 0 := by
    intro he
    exact ha (funext fun i => by rw [Subsingleton.elim i 0];exact he)
  let A : GL (Fin 1) K := ⟨diagonal a,diagonal (fun _ => (a 0)⁻¹),
    by ext i j;rw [Subsingleton.elim i 0,Subsingleton.elim j 0];simp [hn],
    by ext i j;rw [Subsingleton.elim i 0,Subsingleton.elim j 0];simp [hn]⟩
  let γ : principalGL (𝓞 K) K 1 := ⟨principalGLMap _ _ _ A,A,rfl⟩
  refine ⟨γ,?_,?_⟩
  · have hh := hv 0
    change (A.val.map (algebraMap K (AdeleRing (𝓞 K) K)) * g.val) 0 0 ∈ _
    simpa [A,Matrix.mul_apply,Matrix.mulVec,dotProduct,adelicDiagonalVector,mul_comm] using hh
  · change 1 ≤ adelicAdditiveModule (γ.val*g) ∧ adelicAdditiveModule (γ.val*g) < 2
    rwa [map_mul,adelicAdditiveModule_principal,one_mul]

theorem centralizer_one_short (μ : Measure (AdelicGL K 1)) [μ.IsMulLeftInvariant] :
    centralizerBandVolume K 1 μ 1 2 ≤ μ (centralizerShort K) := by
  classical
  let f := (centralizerShort K).indicator (fun _ => (1:ℝ≥0∞))
  have hm : Measurable f := measurable_const.indicator (centralizerShort_measurable K)
  have he : μ (centralizerShort K) = ∫⁻ g, f g ∂μ := by
    unfold f; rw [lintegral_indicator (centralizerShort_measurable K),lintegral_one,
      Measure.restrict_apply_univ]
  rw [he,(adelicPrincipalDomain_fundamental K 1 μ).lintegral_eq_tsum'' f,← lintegral_tsum]
  · apply lintegral_mono
    intro g
    dsimp only
    by_cases h : adelicAdditiveModule g ∈ Ico (1:ℝ) 2
    · obtain ⟨γ,hγ⟩ := centralizerShort_translate K g h
      rw [Set.indicator_of_mem h]
      exact le_trans (le_of_eq (Set.indicator_of_mem hγ (fun _ => (1:ℝ≥0∞))).symm)
        (ENNReal.le_tsum (f := fun δ : principalGL (𝓞 K) K 1 => f (δ • g)) γ)
    rw [Set.indicator_of_notMem h]
    exact bot_le
  · intro γ
    exact (hm.comp (measurable_const_mul γ.val)).aemeasurable

end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Classical ENNReal NNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

theorem centralizer_box_small (v : HeightOneSpectrum (𝓞 K)) (Y : ℝ≥0) :
    (v.asIdeal.absNorm : ℝ≥0∞) * additiveAdeleHaar (𝓞 K) K (additiveBox K Y ∩ additiveSmall v) ≤
      additiveAdeleHaar (𝓞 K) K (additiveBox K Y) := by
  let Q := 𝓞 K ⧸ v.asIdeal
  let : Fintype Q := Fintype.ofFinite _
  choose a ha using (Ideal.Quotient.mk_surjective (I:=v.asIdeal))
  let μ := additiveAdeleHaar (𝓞 K) K
  let S := additiveBox K Y ∩ additiveSmall v
  let t (i : Q) := (fun x => x + additiveTranslate (a i)) ⁻¹' S
  have hd : Pairwise (Function.onFun Disjoint t) := by
    intro i j h
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact h ((ha i).symm.trans ((additiveTranslate_separate v _ _ x hx.2 hy.2).trans (ha j)))
  have hs : MeasurableSet S := (additiveBox_measurable K Y).inter (additiveSmall_open v).measurableSet
  have hh : μ (⋃ i : Q, t i) ≤ μ (additiveBox K Y) := by
    apply measure_mono
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    have hu : (additiveTranslate (a i)).2 ∈ (additiveIntegralMap (𝓞 K) K).range :=
      (additive_diagonal_integral (R:=𝓞 K) (a i : K)).mpr ⟨a i,rfl⟩
    have h₁ : additiveInfinityHomeomorph K (x.1 + 0) ∈ convexBodyLT K (fun _ => Y) := hi.1.1
    have h₂ : x.2 + (additiveTranslate (a i)).2 ∈ (additiveIntegralMap (𝓞 K) K).range := hi.1.2
    exact ⟨by rwa [add_zero] at h₁,by simpa using (additiveIntegralMap (𝓞 K) K).range.sub_mem h₂ hu⟩
  have hv (i : Q) : μ (t i) = μ S := measure_preimage_add_right μ _ _
  rw [measure_iUnion hd (fun i => (measurable_id.add_const _) hs)] at hh
  simp_rw [hv,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  have hc : Fintype.card Q = v.asIdeal.absNorm := (Nat.card_eq_fintype_card (α:=Q)).symm
  rw [hc] at hh
  exact hh

theorem centralizer_box_mul {Y : ℝ≥0} {x y : AdeleRing (𝓞 K) K}
    (hx : x ∈ additiveBox K Y) (hy : y ∈ additiveBox K 1) :
    x*y ∈ additiveBox K Y := by
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  refine ⟨?_,(additiveIntegralMap (𝓞 K) K).range.mul_mem hx.2 hy.2⟩
  change e (x.1*y.1) ∈ convexBodyLT K (fun _ => Y)
  rw [map_mul]
  constructor
  · intro i _
    have h₁ := mem_ball_zero_iff.mp (hx.1.1 i (Set.mem_univ _))
    have h₂ := mem_ball_zero_iff.mp (hy.1.1 i (Set.mem_univ _))
    apply mem_ball_zero_iff.mpr
    rw [show ((e x.1*e y.1).1 i) = (e x.1).1 i * (e y.1).1 i from rfl,norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h₂.le) h₁
  · intro i _
    have h₁ := mem_ball_zero_iff.mp (hx.1.2 i (Set.mem_univ _))
    have h₂ := mem_ball_zero_iff.mp (hy.1.2 i (Set.mem_univ _))
    apply mem_ball_zero_iff.mpr
    rw [show ((e x.1*e y.1).2 i) = (e x.1).2 i * (e y.1).2 i from rfl,norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h₂.le) h₁

end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Classical ENNReal NNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

theorem centralizer_box_volume_mul (K : Type*) [Field K] [NumberField K] (Y : ℝ≥0) :
    additiveAdeleHaar (𝓞 K) K (additiveBox K Y) =
      (Y:ℝ≥0∞)^Module.finrank ℚ K * additiveAdeleHaar (𝓞 K) K (additiveBox K 1) := by
  rw [additiveBox_volume,additiveBox_volume,ENNReal.coe_one,one_pow,mul_one]
  ac_rfl

theorem centralizer_box_norm_le {Y : ℝ≥0} (v : HeightOneSpectrum (𝓞 K))
    (g : AdelicGL K 1) (hg : g.val 0 0 ∈ additiveBox K Y)
    (ht : 1 ≤ adelicAdditiveModule g) (hs : g.val 0 0 ∈ additiveSmall v) :
    (v.asIdeal.absNorm : ℝ≥0∞) ≤ (Y:ℝ≥0∞)^Module.finrank ℚ K := by
  let μ := additiveAdeleHaar (𝓞 K) K
  let V (A : Set (AdeleRing (𝓞 K) K)) : Set (AdelicVector K 1) := Set.pi Set.univ (fun _ => A)
  have he (A) : adelicVectorHaar K 1 (V A) = μ A := by
    unfold V; rw [adelicVectorHaar,Measure.pi_pi]; simp [μ]
  have hi : adelicVectorAction g '' V (additiveBox K 1) ⊆ V (additiveBox K Y ∩ additiveSmall v) := by
    rintro _ ⟨x,hx,rfl⟩ i _
    have hl := hx 0 (Set.mem_univ _)
    change (g.val *ᵥ x) i ∈ _
    rw [show (g.val *ᵥ x) i = g.val 0 0 * x 0 by rw [Subsingleton.elim i 0];simp [mulVec,dotProduct]]
    refine ⟨centralizer_box_mul hg hl,?_⟩
    have hu := additive_finite_membership.mp hl.2 v
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hu
    change Valued.v ((g.val 0 0).2 v * (x 0).2 v) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (bot_le) hu) hs
  have hh := measure_mono (μ:=adelicVectorHaar K 1) hi
  rw [adelicImageVolume_scale,he,he] at hh
  have h1 : 1 ≤ adelicImageVolume g :=
    (ENNReal.toReal_le_toReal (by norm_num) (adelicImageVolume_ne_top g)).mp
      (by rw [ENNReal.toReal_one];exact ht)
  have hv := (mul_le_mul_right (le_trans (le_mul_of_one_le_left' h1) hh)
    (v.asIdeal.absNorm:ℝ≥0∞)).trans (centralizer_box_small v Y)
  rw [centralizer_box_volume_mul K Y] at hv
  have hp : μ (additiveBox K 1) ≠ 0 := by
    have hb := additiveBox_bound K 1
    rw [ENNReal.coe_one,one_pow,mul_one] at hb
    exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr
      (adelicSqrtDiscr_ne_top K))) hb).ne'
  have hf : μ (additiveBox K 1) ≠ ∞ := by
    unfold μ
    rw [additiveBox_volume]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (adelicSqrtDiscr_ne_zero K)) (by finiteness)
  exact (ENNReal.mul_le_mul_iff_left hp hf).mp hv

end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Classical ENNReal NNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

theorem centralizer_radius_pow (K : Type*) [Field K] [NumberField K] :
    ((2 * additiveRadius K:ℝ≥0):ℝ≥0∞)^Module.finrank ℚ K =
      2^(Module.finrank ℚ K+1)*adelicSqrtDiscr K := by
  rw [←ENNReal.coe_pow,mul_pow,additiveRadius,NNReal.rpow_inv_natCast_pow _
    (Module.finrank_pos (R:=ℚ) (M:=K)).ne',ENNReal.coe_mul,ENNReal.coe_mul,
    ENNReal.coe_pow,ENNReal.coe_ofNat,pow_succ,mul_assoc]
  rfl

theorem centralizer_short_tail {g : AdelicGL K 1} (hg : g ∈ centralizerShort K)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : 2^(Module.finrank ℚ K+1)*adelicSqrtDiscr K < (v.asIdeal.absNorm:ℝ≥0∞)) :
    additiveGLAt 1 (.inr v) g ∈ additiveTail 1 (.inr v) := by
  have hh : ¬ g.val 0 0 ∈ additiveSmall v := by
    intro hs
    have hu := centralizer_box_norm_le v g hg.1 hg.2.1 hs
    rw [centralizer_radius_pow] at hu
    exact hv.not_ge hu
  have hi := additive_finite_membership.mp hg.1.2 v
  have he : Valued.v ((g.val 0 0).2 v) = 1 :=
    le_antisymm ((HeightOneSpectrum.mem_adicCompletionIntegers ..).mp hi) (le_of_not_gt hh)
  have he' : (g.val 0 0).2 v * (g.inv 0 0).2 v = 1 := by
    have hh' : g.val 0 0 * g.inv 0 0 = 1 := by
      simpa [Matrix.mul_apply] using congrArg (fun A : MatrixAdeles K 1 => A 0 0) g.val_inv
    exact congrArg (fun x : AdeleRing (𝓞 K) K => x.2 v) hh'
  have hu : (g.inv 0 0).2 v ∈ v.adicCompletionIntegers K := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, ←one_mul (Valued.v _),
      ←he,←map_mul,he',map_one];exact he.ge
  constructor
  · intro i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    exact hi
  · intro i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    exact hu

end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Classical ENNReal NNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

theorem centralizer_residue_le (v : HeightOneSpectrum (𝓞 K)) :
    ringChar (𝓞 K ⧸ v.asIdeal) ≤ v.asIdeal.absNorm := by
  refine Nat.le_of_dvd (lt_trans Nat.zero_lt_one (additiveNorm_gt v)) ?_
  apply (CharP.cast_eq_zero_iff (𝓞 K ⧸ v.asIdeal) _ _).mp
  rw [←map_natCast (Ideal.Quotient.mk v.asIdeal),Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.absNorm_mem _

theorem centralizer_short_tail_prime {g : AdelicGL K 1} (hg : g ∈ centralizerShort K)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : 2^(Module.finrank ℚ K+1)*adelicSqrtDiscr K <
      (ringChar (𝓞 K ⧸ v.asIdeal):ℝ≥0∞)) :
    additiveGLAt 1 (.inr v) g ∈ additiveTail 1 (.inr v) :=
  centralizer_short_tail hg v (hv.trans_le (Nat.cast_le.mpr (centralizer_residue_le v)))

theorem centralizer_arch_bound (K : Type*) [Field K] [NumberField K] :
    additiveAdeleHaar (𝓞 K) K (additiveBox K (2 * additiveRadius K)) ≤
      2^(3*Module.finrank ℚ K + 1) := by
  rw [additiveBox_volume,centralizer_radius_pow]
  have hπ : (NNReal.pi:ℝ≥0∞) ≤ 2^2 := by
    exact_mod_cast (show NNReal.pi ≤ 2^2 by
      exact_mod_cast (show Real.pi ≤ (2:ℝ)^2 by linarith [Real.pi_lt_four]))
  have hf : (convexBodyLTFactor K:ℝ≥0∞) ≤ 2^Module.finrank ℚ K := by
    unfold convexBodyLTFactor
    rw [ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_pow,ENNReal.coe_ofNat,
      ←card_add_two_mul_card_eq_rank,pow_add,pow_mul]
    exact mul_le_mul_right (pow_le_pow_left' hπ _) _
  calc
    _ = 2^nrComplexPlaces K * ((convexBodyLTFactor K:ℝ≥0∞) * 2^(Module.finrank ℚ K+1)) := by
      rw [←mul_assoc (convexBodyLTFactor K:ℝ≥0∞),←mul_assoc (2^nrComplexPlaces K:ℝ≥0∞),
        mul_left_comm,ENNReal.inv_mul_cancel (adelicSqrtDiscr_ne_zero K) (adelicSqrtDiscr_ne_top K),
        mul_one]
    _ ≤ 2^Module.finrank ℚ K * (2^Module.finrank ℚ K * 2^(Module.finrank ℚ K+1)) := by
      have hh := card_add_two_mul_card_eq_rank K
      gcongr
      · norm_num
      · omega
    _ = _ := by rw [←pow_add,←pow_add];congr 1;omega

end
end Matrices
