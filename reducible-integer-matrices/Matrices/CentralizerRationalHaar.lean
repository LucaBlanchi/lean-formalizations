module

public import Matrices.AdelicAdditiveVector
public import Matrices.AdelicAdditiveBasisHaar
public import Matrices.AdelicAdditiveArchCoordinates
public import Matrices.AdelicAdditiveCoordinates

@[expose] public section

namespace Matrices
open NumberField MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] [MeasurableSpace E] [MeasurableSpace F]
    {Γ : AddSubgroup E} {Λ : AddSubgroup F} {μ : Measure E} {ν : Measure F}

/-- A Haar measure normalized by an exact measurable tile of the diagonal subgroup. -/
def CentralizerUnitCell (Γ : AddSubgroup E) (μ : Measure E) : Prop :=
  ∃ D : Set E, ExactCell Γ D ∧ MeasurableSet D ∧ μ D = 1

theorem CentralizerUnitCell.pi (h : CentralizerUnitCell Γ μ) [SigmaFinite μ] (ι : Type*) [Fintype ι] :
    CentralizerUnitCell (additiveCopies ι Γ) (Measure.pi fun _ => μ) := by
  obtain ⟨D,hd,hm,hu⟩ := h
  refine ⟨_,exactCell_product ι hd,MeasurableSet.univ_pi (fun _ => hm),?_⟩
  rw [Measure.pi_pi]
  simp [hu]

theorem CentralizerUnitCell.prod (h : CentralizerUnitCell Γ μ) (k : CentralizerUnitCell Λ ν)
    [SFinite ν] : CentralizerUnitCell (Γ.prod Λ) (μ.prod ν) := by
  obtain ⟨D,hd,hm,hu⟩ := h
  obtain ⟨T,ht,hn,hv⟩ := k
  refine ⟨D ×ˢ T,?_,hm.prod hn,by rw [Measure.prod_prod,hu,hv,one_mul]⟩
  intro z
  obtain ⟨x,hx,hux⟩ := hd z.1
  obtain ⟨y,hy,huy⟩ := ht z.2
  refine ⟨⟨(x,y),x.property,y.property⟩,⟨hx,hy⟩,?_⟩
  intro p hp
  exact Subtype.ext (Prod.ext (congrArg Subtype.val (hux ⟨p.val.1,p.property.1⟩ hp.1))
    (congrArg Subtype.val (huy ⟨p.val.2,p.property.2⟩ hp.2)))

theorem centralizerUnitCell_adele (K : Type*) [Field K] [NumberField K] :
    CentralizerUnitCell (AdeleRing.principalSubgroup (𝓞 K) K) (additiveAdeleHaar (𝓞 K) K) :=
  ⟨_,additive_adele_exact (𝓞 K) K,additiveAdeleCell_measurable (𝓞 K) K,
     additiveAdeleHaar_cell (𝓞 K) K⟩

theorem CentralizerUnitCell.transport (h : CentralizerUnitCell Γ μ)
    (e : E ≃+ F) (he : Measurable e) (hi : Measurable e.symm)
    (hΓ : Γ.map e.toAddMonoidHom = Λ) :
    CentralizerUnitCell Λ (μ.map e) := by
  obtain ⟨D,hd,hm,hu⟩ := h
  have hm' : MeasurableSet (e '' D) := by
    rw [show e '' D = e.symm ⁻¹' D from e.toEquiv.image_eq_preimage_symm _]
    exact hi hm
  refine ⟨e '' D,?_,hm',by rw [Measure.map_apply he hm',Set.preimage_image_eq _ e.injective,hu]⟩
  rw [← hΓ]
  intro y
  obtain ⟨a,ha,hu⟩ := hd (e.symm y)
  refine ⟨⟨e a,a,a.property,rfl⟩,⟨_,ha,?_⟩,?_⟩
  · rw [map_add,AddEquiv.apply_symm_apply]
  · rintro ⟨_,b,hb,rfl⟩ ⟨z,hz,he⟩
    have hh : b+e.symm y = z := by
      apply e.injective
      rw [map_add,AddEquiv.apply_symm_apply,he]
      rfl
    have h := hu ⟨b,hb⟩ (show b+e.symm y ∈ D by rw [hh];exact hz)
    exact Subtype.ext (congrArg e (congrArg Subtype.val h))

variable [TopologicalSpace E] [TopologicalSpace F] [IsTopologicalAddGroup E]
    [IsTopologicalAddGroup F] [BorelSpace E] [BorelSpace F]
    [LocallyCompactSpace F] [SecondCountableTopology F]
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] [Countable Λ]

theorem CentralizerUnitCell.preserving (h : CentralizerUnitCell Γ μ)
    (k : CentralizerUnitCell Λ ν) (e : E ≃+ F) (he : Continuous e) (hi : Continuous e.symm)
    (hΓ : Γ.map e.toAddMonoidHom = Λ) : MeasurePreserving e μ ν := by
  have : (μ.map e).IsAddHaarMeasure := AddEquiv.isAddHaarMeasure_map μ e he hi
  obtain ⟨D,hd,hm,hu⟩ := h.transport e he.measurable hi.measurable hΓ
  obtain ⟨T,ht,hn,hv⟩ := k
  have hD : ν D = 1 := ((exactCell_fundamental hd hm ν).measure_eq
    (exactCell_fundamental ht hn ν)).trans hv
  refine ⟨he.measurable,?_⟩
  let c := Measure.addHaarScalarFactor (μ.map e) ν
  have heq : μ.map e = c • ν := Measure.isAddLeftInvariant_eq_smul _ _
  have hc : (c : ℝ≥0∞) = 1 := by
    rw [heq,Measure.smul_apply,hD] at hu
    simpa using hu
  have h1 : c = 1 := ENNReal.coe_injective (by simpa using hc)
  rwa [h1,one_smul] at heq

end
end Matrices

namespace Matrices.Prescribed
open NumberField MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

abbrev RatAdele := ℝ × FinRing ℚ
def ratDiag : ℚ →+* RatAdele := (algebraMap ℚ ℝ).prod (algebraMap ℚ (FinRing ℚ))
def ratAdeleHaar : Measure RatAdele := volume.prod (additiveFiniteHaar (𝓞 ℚ) ℚ)

instance ratAdeleHaar_haar : ratAdeleHaar.IsAddHaarMeasure := by
  unfold ratAdeleHaar
  infer_instance

instance ratAdeleHaar_sigma : SigmaFinite ratAdeleHaar := by
  unfold ratAdeleHaar
  infer_instance

theorem centralizerUnitCell_rat :
    CentralizerUnitCell ratDiag.toAddMonoidHom.range ratAdeleHaar := by
  let S := (additiveIntegralMap (𝓞 ℚ) ℚ).range
  let F := algebraMap ℚ (FinRing ℚ)
  refine ⟨Set.Ico 0 1 ×ˢ (S : Set (FinRing ℚ)),?_,
    measurableSet_Ico.prod ((additiveIntegralMap_embedding (𝓞 ℚ) ℚ).isOpen_range.measurableSet),?_⟩
  · intro x
    obtain ⟨b,hb⟩ := additive_finite_approx x.2
    change x.2 - F b ∈ S at hb
    let a := ⌊x.1-(b:ℝ)⌋
    let t : ℚ := -(a:ℚ) - b
    have hu : ∀ c : ℚ, F c ∈ S ↔ ∃ z : ℤ, (z : ℚ) = c := by
      intro c
      rw [show F c ∈ S ↔ ∃ z : 𝓞 ℚ, (z : ℚ) = c from
        additive_finite_integral_iff (𝓞 ℚ) ℚ c]
      exact ⟨fun ⟨z,hz⟩ => ⟨_,(Rat.ringOfIntegersEquiv_apply_coe z).trans hz⟩,
        fun ⟨z,hz⟩ => ⟨_,(Rat.ringOfIntegersEquiv_symm_apply_coe z).trans hz⟩⟩
    refine ⟨⟨ratDiag t,t,rfl⟩,?_,?_⟩
    · change (t:ℝ)+x.1 ∈ Set.Ico (0:ℝ) 1 ∧ F t+x.2 ∈ S
      constructor
      · rw [show (t:ℝ)+x.1 = x.1-(b:ℝ)-a by unfold t; push_cast; ring]
        exact ⟨sub_nonneg.mpr (Int.floor_le _),sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
      · rw [show F t+x.2 = F (-(a:ℚ)) + (x.2-F b) by unfold t; rw [map_sub];abel]
        exact S.add_mem ((hu _).mpr ⟨-a,by simp⟩) hb
    · rintro ⟨_,c,rfl⟩ ⟨hc,hd⟩
      change F c+x.2 ∈ S at hd
      change (c:ℝ)+x.1 ∈ Set.Ico (0:ℝ) 1 at hc
      have hh : F (c+b) ∈ S := by
        rw [map_add,show F c+F b = (F c+x.2)-(x.2-F b) by abel]
        exact S.sub_mem hd hb
      obtain ⟨z,hz⟩ := (hu _).mp hh
      have hz' : (z:ℝ) = (c:ℝ)+b := by exact_mod_cast hz
      have haz : a = -z := by
        apply Int.floor_eq_iff.mpr
        push_cast
        exact ⟨by linarith [hc.1],by linarith [hc.2]⟩
      apply Subtype.ext
      change ratDiag c = ratDiag t
      rw [show t = c by unfold t; rw [haz,Int.cast_neg,neg_neg,hz,add_sub_cancel_right]]
  · unfold ratAdeleHaar
    rw [Measure.prod_prod,Real.volume_Ico,show additiveFiniteHaar (𝓞 ℚ) ℚ S = 1 from
      additiveFiniteHaar_integral (𝓞 ℚ) ℚ]
    simp

end
end Matrices.Prescribed
