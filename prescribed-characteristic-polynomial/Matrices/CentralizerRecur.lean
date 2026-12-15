module

public import Matrices.CentralizerShort
public import Matrices.CentralizerUnimodular
public import Matrices.AdelicAdditiveChart
public import Matrices.AdelicAdditiveNonprimitive
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal NNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem centralizer_extend_column {b : Fin (n+1)} (hb : 0 ≠ b)
    {x : Fin (n+1) → K} (hx : x ≠ 0) : ∃ A : GL (Fin (n+1)) K, ∀ i, A.val i 0 = x i := by
  obtain ⟨j,hj,c,hc⟩ : ∃ j, (0:Fin (n+1)) ≠ j ∧ ∃ c : K, x 0 + c*x j ≠ 0 := by
    by_cases h : x 0 = 0
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
      change x j ≠ 0 at hj
      exact ⟨j,by rintro rfl;exact hj h,1,by simpa [h] using hj⟩
    exact ⟨b,hb,0,by simpa using h⟩
  let u := (x 0 + c*x j)⁻¹
  have hh := additiveColumn_det hj x c u (mul_inv_cancel₀ hc)
  exact ⟨GeneralLinearGroup.mk'' _ (hh.symm ▸ isUnit_one),additiveColumn_first hj x c u⟩

theorem centralizer_principal_short {b : Fin (n+1)} (hb : 0 ≠ b)
    (g : AdelicGL K (n+1)) (h : adelicAdditiveModule g < 2) :
    ∃ γ : principalGL (𝓞 K) K (n+1),
      ∀ i, (g*γ.val).val i 0 ∈ additiveBox K (2*additiveRadius K) := by
  obtain ⟨x,hx,hv⟩ := adelic_short_vector (by omega) g h
  obtain ⟨A,ha⟩ := centralizer_extend_column hb hx
  refine ⟨⟨principalGLMap _ _ _ A,A,rfl⟩,?_⟩
  intro i
  change (g.val * A.val.map (algebraMap K (AdeleRing (𝓞 K) K))) i 0 ∈ _
  simpa only [Matrix.mul_apply,Matrix.map_apply,ha,mulVec,dotProduct,adelicDiagonalVector] using hv i

def centralizerCell (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Set (AdelicGL K n) := {Y | Y⁻¹ ∈ adelicPrincipalDomain K n}

theorem centralizerCell_measurable (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    MeasurableSet (centralizerCell K n) := measurable_inv (adelicPrincipalDomain_measurable K n)

theorem centralizer_reduce_stabilizer (u : AdelicVector K n) (Y : AdelicGL K n) :
    ∃ γ : principalGL (𝓞 K) K (n+1), ∃ Z ∈ centralizerCell K n,
      ∃ v ∈ adelicVectorCell K n, additiveStabilizer u Y * γ.val = additiveStabilizer v Z := by
  obtain ⟨δ,hδ,_⟩ := adelicPrincipalDomain_exact K n Y⁻¹
  obtain ⟨A,hA⟩ := (δ⁻¹).property
  have hd : Y * (principalGLMap _ _ _ A) ∈ centralizerCell K n := by
    change (Y * (principalGLMap _ _ _ A))⁻¹ ∈ adelicPrincipalDomain K n
    rw [hA,Subgroup.coe_inv,_root_.mul_inv_rev,inv_inv]
    exact hδ
  let t := u ᵥ* (principalGLMap (𝓞 K) K n A).val
  have he : ExactCell (additiveCopies (Fin n) (AdeleRing.principalSubgroup (𝓞 K) K))
      (adelicVectorCell K n) := exactCell_product _ (additive_adele_exact (𝓞 K) K)
  obtain ⟨z,hz,_⟩ := he t
  choose a ha using z.property
  have hw : principalGLMap (𝓞 K) K (n+1) (additiveStabilizer a A) =
      additiveStabilizer z.val (principalGLMap _ _ _ A) := by
    apply Units.ext
    ext i j : 1
    change algebraMap K (AdeleRing (𝓞 K) K) (additiveStabMat a A.val i j) =
      additiveStabMat z.val _ i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [ha]
    rfl
  refine ⟨⟨_,_,hw⟩,_,hd,_,hz,?_⟩
  exact additiveStabilizer_mul _ _ _ _

end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal NNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def centralizerBand (K : Type*) [Field K] [NumberField K] (n : ℕ) : Set (AdelicGL K n) :=
  {g | 1 ≤ adelicAdditiveModule g⁻¹ ∧ adelicAdditiveModule g⁻¹ < 2}

def centralizerBox (K : Type*) [Field K] [NumberField K] (n : ℕ) : Set (AdelicVector K n) :=
  Set.pi Set.univ (fun _ => additiveBox K (2*additiveRadius K))

def centralizerCol (g : AdelicGL K (n+1)) : AdelicVector K (n+1) :=
  fun i => g.val i 0

def centralizerCore (g : AdelicGL K (n+1)) : AdelicGL K n :=
  additiveSelect (g.val.submatrix Fin.succ Fin.succ)

def centralizerRow (g : AdelicGL K (n+1)) : AdelicVector K n :=
  fun i => g.val 0 i.succ

def centralizerFibreSet (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Set (AdelicGL K (n+1)) :=
  {g | centralizerCore g ∈ centralizerCell K n ∧ centralizerRow g ∈ adelicVectorCell K n}

def centralizerRegion (K : Type*) [Field K] [NumberField K] (b : Fin (n+1)) :
    Set (AdelicGL K (n+1)) :=
  {g | g ∈ centralizerBand K (n+1) ∧ centralizerCol g ∈ centralizerBox K (n+1) ∧
    (centralizerCol (additiveSection 0 b (centralizerCol g)) = centralizerCol g →
      (additiveSection 0 b (centralizerCol g))⁻¹*g ∈ centralizerFibreSet K n)}

theorem centralizerBand_measurable (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    MeasurableSet (centralizerBand K n) := measurable_inv (adelicAdditiveModule_band 1 2)

theorem centralizerBox_measurable (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    MeasurableSet (centralizerBox K n) :=
  exactCell_product_measurable _ (additiveBox_measurable K _)

theorem centralizerCol_measurable :
    Measurable (centralizerCol (K:=K) (n:=n)) :=
  Measurable.of_eval fun i =>
    ((continuous_apply_apply i 0).comp (Units.continuous_val (M:=MatrixAdeles K (n+1)))).measurable

theorem centralizerFibreSet_measurable (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    MeasurableSet (centralizerFibreSet K n) := by
  let : MeasurableSpace (MatrixAdeles K n) := borel _
  have : BorelSpace (MatrixAdeles K n) := ⟨rfl⟩
  have hc : Continuous (fun g : AdelicGL K (n+1) => g.val.submatrix Fin.succ Fin.succ) := by
    exact continuous_matrix fun i j => (continuous_apply_apply i.succ j.succ).comp
      (Units.continuous_val (M:=MatrixAdeles K (n+1)))
  have ht : Measurable (centralizerCore (K:=K) (n:=n)) :=
    additiveSelectGL_measurable.comp hc.measurable
  have hr : Measurable (centralizerRow (K:=K) (n:=n)) :=
    Measurable.of_eval fun i => ((continuous_apply_apply 0 i.succ).comp
      (Units.continuous_val (M:=MatrixAdeles K (n+1)))).measurable
  exact (ht (centralizerCell_measurable K n)).inter
    (hr (exactCell_product_measurable _ (additiveAdeleCell_measurable (𝓞 K) K)))

theorem centralizerRegion_measurable (K : Type*) [Field K] [NumberField K] (b : Fin (n+1)) :
    MeasurableSet (centralizerRegion K b) := by
  have hc := centralizerCol_measurable (K:=K) (n:=n)
  have he := (additiveSection_measurable 0 b).comp hc
  have hh := measurableSet_eq_fun (hc.comp he) hc
  have hu := (he.inv.mul measurable_id') (centralizerFibreSet_measurable K n)
  exact (centralizerBand_measurable K (n+1)).inter ((hc (centralizerBox_measurable K (n+1))).inter
    (by simp only [imp_iff_not_or];exact hh.compl.union hu))

end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal NNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem centralizerFibreSet_stab (u : AdelicVector K n) (Y : AdelicGL K n) :
    additiveStabilizer u Y ∈ centralizerFibreSet K n ↔
      Y ∈ centralizerCell K n ∧ u ∈ adelicVectorCell K n := by
  have he : centralizerCore (additiveStabilizer u Y) = Y := by
    have hh : (additiveStabilizer u Y).val.submatrix Fin.succ Fin.succ = Y.val :=
      Matrix.ext fun i j => additiveStabMat_core u Y.val i j
    rw [centralizerCore,hh]
    exact Units.ext (additiveSelect_val Y.isUnit)
  have ht : centralizerRow (additiveStabilizer u Y) = u :=
    funext fun _ => additiveStabMat_top u Y.val _
  simp [centralizerFibreSet,he,ht]

theorem centralizerBand_right {g : AdelicGL K n} (hg : g ∈ centralizerBand K n)
    (γ : principalGL (𝓞 K) K n) : g*γ.val ∈ centralizerBand K n := by
  have hh : adelicAdditiveModule (g*γ.val)⁻¹ = adelicAdditiveModule g⁻¹ := by
    rw [_root_.mul_inv_rev,map_mul,←Subgroup.coe_inv,adelicAdditiveModule_principal,one_mul]
  simpa only [centralizerBand,Set.mem_ofPred_eq,hh] using hg

theorem centralizer_representative {b : Fin (n+1)} (hb : 0 ≠ b)
    {g : AdelicGL K (n+1)} (hg : g ∈ centralizerBand K (n+1)) :
    ∃ γ : principalGL (𝓞 K) K (n+1), g*γ.val ∈ centralizerRegion K b := by
  have ht : adelicAdditiveModule g < 2 := by
    have hh := hg.1
    rw [←one_mul (adelicAdditiveModule g)] 
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hh (adelicAdditiveModule_pos g).le) ?_
    rw [←map_mul,inv_mul_cancel,map_one]
    norm_num
  obtain ⟨γ,hx⟩ := centralizer_principal_short hb g ht
  let G := g*γ.val
  let s := additiveSection 0 b (centralizerCol G)
  by_cases hs : centralizerCol s = centralizerCol G
  · have hh (i : Fin (n+1)) : (G.val * (1 : AdelicGL K (n+1)).val) i 0 = s.val i 0 := by
      rw [Units.val_one,mul_one]
      exact congrFun hs.symm i
    obtain ⟨u,Y,hY⟩ := additiveStabilizer_factor G 1 s hh
    rw [mul_one] at hY
    obtain ⟨δ,Z,hZ,v,hv,he⟩ := centralizer_reduce_stabilizer u Y
    have heq : g*(γ*δ).val = s*additiveStabilizer v Z := by
      change g*(γ.val*δ.val) = _
      rw [←mul_assoc,show g*γ.val = _ from hY,mul_assoc,he]
    have hcol : centralizerCol (g*(γ*δ).val) = centralizerCol G := by
      rw [heq]
      exact (funext fun i => additiveStabilizer_first s v Z i).trans hs
    refine ⟨γ*δ,centralizerBand_right hg _,?_,?_⟩
    · rw [hcol];exact fun i _ => hx i
    · intro _
      rw [hcol,heq,show additiveSection 0 b (centralizerCol G) = s from rfl,inv_mul_cancel_left]
      exact (centralizerFibreSet_stab _ _).mpr ⟨hZ,hv⟩
  exact ⟨γ,centralizerBand_right hg _,fun i _ => hx i,fun h => (hs h).elim⟩

end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal NNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem centralizerBandVolume_inv (μ : Measure (AdelicGL K n)) [μ.IsHaarMeasure] :
    centralizerBandVolume K n μ 1 2 = μ (centralizerCell K n ∩ centralizerBand K n) := by
  have := adelicGL_inv μ
  rw [centralizerBandVolume_eq K n μ (adelicPrincipalDomain_fundamental K n μ)]
  exact (Measure.measure_preimage_inv μ _).symm

theorem centralizerBandVolume_cover (μ : Measure (AdelicGL K (n+1))) [μ.IsHaarMeasure]
    {b : Fin (n+1)} (hb : 0 ≠ b) :
    centralizerBandVolume K (n+1) μ 1 2 ≤ μ (centralizerRegion K b) := by
  classical
  have := adelicGL_inv μ
  let f := (centralizerRegion K b).indicator (fun _ => (1:ℝ≥0∞))
  have hm : Measurable f := measurable_const.indicator (centralizerRegion_measurable K b)
  have he : μ (centralizerRegion K b) = ∫⁻ g, f g⁻¹ ∂μ := by
    rw [lintegral_inv_eq_self f]
    unfold f
    rw [lintegral_indicator (centralizerRegion_measurable K b),lintegral_one,
      Measure.restrict_apply_univ]
  rw [he,(adelicPrincipalDomain_fundamental K (n+1) μ).lintegral_eq_tsum'' (fun g => f g⁻¹),
    ← lintegral_tsum]
  · apply lintegral_mono
    intro g
    dsimp only
    by_cases h : adelicAdditiveModule g ∈ Set.Ico (1:ℝ) 2
    · have h' : g⁻¹ ∈ centralizerBand K (n+1) := by
        simpa only [centralizerBand,Set.mem_ofPred_eq,Set.mem_Ico,inv_inv] using h
      obtain ⟨γ,hγ⟩ := centralizer_representative hb h'
      rw [Set.indicator_of_mem h]
      refine le_trans ?_ (ENNReal.le_tsum (f := fun δ : principalGL (𝓞 K) K (n+1) =>
        f (δ • g)⁻¹) γ⁻¹)
      change 1 ≤ f ((γ⁻¹).val * g)⁻¹
      rw [Subgroup.coe_inv,_root_.mul_inv_rev,inv_inv]
      exact (Set.indicator_of_mem hγ (fun _ => (1:ℝ≥0∞))).ge
    rw [Set.indicator_of_notMem h]
    exact bot_le
  · intro γ
    exact (hm.comp (measurable_const_mul γ.val).inv).aemeasurable

end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal NNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem centralizerBand_stab {s : AdelicGL K (n+1)} (hs : s.val.det = 1)
    (u : AdelicVector K n) (Y : AdelicGL K n) :
    s * additiveStabilizer u Y ∈ centralizerBand K (n+1) ↔ Y ∈ centralizerBand K n := by
  have hd : GeneralLinearGroup.det s = 1 := Units.ext hs
  have he : adelicAdditiveModule (s * additiveStabilizer u Y)⁻¹ = adelicAdditiveModule Y⁻¹ := by
    rw [adelicAdditiveModule_det,adelicAdditiveModule_det,map_inv,map_inv,map_mul,
      hd,one_mul,additiveStabilizer_det,map_inv,map_inv]
  simp only [centralizerBand,Set.mem_ofPred_eq,he]

theorem centralizerRegion_stab {b : Fin (n+1)} {x : AdelicVector K (n+1)}
    (hd : (additiveSection 0 b x).val.det = 1)
    (hc : ∀ i, (additiveSection 0 b x).val i 0 = x i)
    (u : AdelicVector K n) (Y : AdelicGL K n) :
    additiveSection 0 b x * additiveStabilizer u Y ∈ centralizerRegion K b ↔
      x ∈ centralizerBox K (n+1) ∧ Y ∈ centralizerCell K n ∩ centralizerBand K n ∧
        u ∈ adelicVectorCell K n := by
  have he : centralizerCol (additiveSection 0 b x * additiveStabilizer u Y) = x :=
    funext fun i => (additiveStabilizer_first _ _ _ i).trans (hc i)
  have he' : centralizerCol (additiveSection 0 b x) = x := funext hc
  simp only [centralizerRegion,Set.mem_ofPred_eq,centralizerBand_stab hd,he,he',
    inv_mul_cancel_left,centralizerFibreSet_stab,Set.mem_inter_iff]
  tauto

theorem centralizerBand_weight {Y : AdelicGL K n} (h : Y ∈ centralizerBand K n) :
    (adelicImageVolume Y)⁻¹ ≤ 2 := by
  have he : adelicImageVolume Y⁻¹ = (adelicImageVolume Y)⁻¹ := by
    apply ENNReal.eq_inv_of_mul_eq_one_left
    rw [←adelicImageVolume_mul,inv_mul_cancel,adelicImageVolume_one]
  rw [←he]
  apply (ENNReal.toReal_le_toReal (adelicImageVolume_ne_top _) (by norm_num)).mp
  rw [ENNReal.toReal_ofNat];exact h.2.le

theorem centralizerFibre_bound (μ : Measure (AdelicGL K n)) [μ.IsHaarMeasure]
    {b : Fin (n+1)} {x : AdelicVector K (n+1)}
    (hd : (additiveSection 0 b x).val.det = 1)
    (hc : ∀ i, (additiveSection 0 b x).val i 0 = x i) :
    additiveFibre μ ((centralizerRegion K b).indicator (fun _ => 1)) (additiveSection 0 b x) ≤
      (centralizerBox K (n+1)).indicator (fun _ => 2 * centralizerBandVolume K n μ 1 2) x := by
  let D := centralizerCell K n ∩ centralizerBand K n
  have hm : MeasurableSet D := (centralizerCell_measurable K n).inter (centralizerBand_measurable K n)
  by_cases hx : x ∈ centralizerBox K (n+1)
  · rw [Set.indicator_of_mem hx,centralizerBandVolume_inv]
    have he : (∫⁻ y, D.indicator (fun _ => (2:ℝ≥0∞)) y ∂μ) = 2*μ D := by
      rw [lintegral_indicator hm,setLIntegral_const]
    rw [←he]
    apply lintegral_mono
    intro Y
    dsimp only
    by_cases hY : Y ∈ D
    · rw [Set.indicator_of_mem hY]
      have hv : (fun u : AdelicVector K n =>
          (centralizerRegion K b).indicator (fun _ => (1:ℝ≥0∞))
            (additiveSection 0 b x * additiveStabilizer u Y)) =
          (adelicVectorCell K n).indicator (fun _ => 1) := by
        funext u
        unfold D at hY
        simp only [Set.indicator,centralizerRegion_stab hd hc,hx,hY,true_and]
      have hm' : MeasurableSet (adelicVectorCell K n) := exactCell_product_measurable _ (additiveAdeleCell_measurable (𝓞 K) K)
      rw [hv,lintegral_indicator hm',
        setLIntegral_const,adelicVectorHaar_cell,mul_one,mul_one]
      exact centralizerBand_weight hY.2
    have hu : ∀ u : AdelicVector K n,
        additiveSection 0 b x * additiveStabilizer u Y ∉ centralizerRegion K b :=
      fun u h => hY ((centralizerRegion_stab hd hc _ _).mp h).2.1
    simp [hu]
  have hu : ∀ (Y : AdelicGL K n) (u : AdelicVector K n),
      additiveSection 0 b x * additiveStabilizer u Y ∉ centralizerRegion K b :=
    fun Y u h => hx ((centralizerRegion_stab hd hc _ _).mp h).1
  simp [additiveFibre,hu,hx]

end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal NNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem centralizerBox_bound (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    adelicVectorHaar K n (centralizerBox K n) ≤ (2^(3*Module.finrank ℚ K+1))^n := by
  rw [adelicVectorHaar,centralizerBox,Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_pow_left' (centralizer_arch_bound K) n

theorem centralizerRegion_bound {b : Fin (n+1)} (hb : 0 ≠ b)
    (μ : Measure (AdelicGL K n)) [μ.IsHaarMeasure] [SFinite μ] :
    adelicColumnMeasure b μ (centralizerRegion K b) ≤
      2 * centralizerBandVolume K n μ 1 2 * (2^(3*Module.finrank ℚ K+1))^(n+1) := by
  let f := (centralizerRegion K b).indicator (fun _ => (1:ℝ≥0∞))
  have hm : Measurable f := measurable_const.indicator (centralizerRegion_measurable K b)
  have he : adelicColumnMeasure b μ (centralizerRegion K b) = ∫⁻ g, f g ∂adelicColumnMeasure b μ := by
    unfold f
    rw [lintegral_indicator (centralizerRegion_measurable K b),lintegral_one,
      Measure.restrict_apply_univ]
  rw [he,adelicColumnMeasure_lintegral b μ hm]
  refine le_trans (b := ∫⁻ x, (centralizerBox K (n+1)).indicator
    (fun _ => 2 * centralizerBandVolume K n μ 1 2) x ∂adelicVectorHaar K (n+1)) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [additiveSection_ae K hb] with x hx
    exact centralizerFibre_bound μ hx.1 hx.2
  rw [lintegral_indicator (centralizerBox_measurable K _),setLIntegral_const]
  exact mul_le_mul_right (centralizerBox_bound K _) _

theorem centralizer_recurrence {b : Fin (n+1)} (hb : 0 ≠ b)
    (μ : Measure (AdelicGL K n)) [μ.IsHaarMeasure] [SFinite μ]
    (ν : Measure (AdelicGL K (n+1))) [ν.IsHaarMeasure]
    {C : ℝ≥0∞} (he : ν = C • adelicColumnMeasure b μ) :
    centralizerBandVolume K (n+1) ν 1 2 ≤
      C * (2 * centralizerBandVolume K n μ 1 2 * (2^(3*Module.finrank ℚ K+1))^(n+1)) := by
  apply (centralizerBandVolume_cover ν hb).trans
  rw [he,Measure.smul_apply]
  exact mul_le_mul_right (centralizerRegion_bound hb μ) _

end
end Matrices
