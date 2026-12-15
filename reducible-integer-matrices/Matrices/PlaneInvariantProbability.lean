module

public import Matrices.PlaneProbability

@[expose] public section

namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real Filter
open scoped ENNReal Topology
noncomputable section

variable {n : ℕ}

def rotatePlane (e : Rotation n) (W : PlaneSpace n) : PlaneSpace n :=
  ⟨W.carrier.map e.toLinearEquiv.toLinearMap,
    (equivMapOfInjective e.toLinearEquiv.toLinearMap e.injective W.carrier).finrank_eq.symm.trans W.dim⟩

theorem planeWindow_rotation (e : Rotation n) (p : PlanePair n) :
    Prod.map e e p ∈ planeWindow n ↔ p ∈ planeWindow n := by
  have hr : BinaryReduced (e p.1) (e p.2) ↔ BinaryReduced p.1 p.2 := by
    have hh (u v : RealVector n) : BinaryReduced u v ↔
        u ≠ 0 ∧ 2 * |inner ℝ u v| ≤ ‖u‖^2 ∧ ‖u‖ ≤ ‖v‖ :=
      ⟨fun h => ⟨h.nz,h.strip,h.length⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
    simp [hh,e.inner_map_map]
  simp [planeWindow,binaryDomain,hr,binaryArea,e.inner_map_map]

def rotatePair (e : Rotation n) (p : planeWindow n) : planeWindow n :=
  ⟨Prod.map e e p.val,(planeWindow_rotation e _).mpr p.property⟩

theorem rotatePair_measurable (e : Rotation n) : Measurable (rotatePair e) :=
  ((e.continuous.measurable.prodMap e.continuous.measurable).comp
    measurable_subtype_coe).subtype_mk

theorem rotatePlane_on_pairs (e : Rotation n) (p : planeWindow n) :
    rotatePlane e (planeFromPair p) = planeFromPair (rotatePair e p) := by
  unfold rotatePlane planeFromPair
  congr 1
  rw [Submodule.map_span,Set.image_insert_eq,Set.image_singleton]
  rfl

theorem rotatePlane_measurable (e : Rotation n) : Measurable (rotatePlane e) := by
  intro s hs
  change MeasurableSet (planeFromPair ⁻¹' (rotatePlane e ⁻¹' s))
  rw [← Set.preimage_comp,show rotatePlane e ∘ planeFromPair = planeFromPair ∘ rotatePair e from
    funext (rotatePlane_on_pairs e),Set.preimage_comp]
  exact rotatePair_measurable e (planeFromPair_measurable hs)

theorem rotatePair_measurePreserving (e : Rotation n) :
    MeasurePreserving (rotatePair e) (volume.comap Subtype.val) (volume.comap Subtype.val) := by
  have hp : MeasurePreserving (Prod.map e e) := by
    rw [Measure.volume_eq_prod]
    exact e.measurePreserving.prod e.measurePreserving
  refine ⟨rotatePair_measurable e,?_⟩
  ext s hs
  rw [Measure.map_apply (rotatePair_measurable e) hs,
    Measure.comap_apply _ Subtype.val_injective (MeasurableEmbedding.subtype_coe (planeWindow_measurable n)).measurableSet_image' _ (rotatePair_measurable e hs),
    Measure.comap_apply _ Subtype.val_injective (MeasurableEmbedding.subtype_coe (planeWindow_measurable n)).measurableSet_image' _ hs]
  have he : Subtype.val '' (rotatePair e ⁻¹' s) = Prod.map e e ⁻¹' (Subtype.val '' s) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨rotatePair e p,hp,rfl⟩
    · rintro ⟨p,hp,h⟩
      have hh := (planeWindow_rotation e x).mp (h ▸ p.property)
      refine ⟨⟨x,hh⟩,?_,rfl⟩
      rw [Set.mem_preimage,show rotatePair e ⟨x,hh⟩ = p from Subtype.ext h.symm]
      exact hp
  rw [he,hp.measure_preimage (((MeasurableEmbedding.subtype_coe
    (planeWindow_measurable _)).measurableSet_image' hs).nullMeasurableSet)]

theorem planeProbability_rotation (e : Rotation n) :
    MeasurePreserving (rotatePlane e) (planeProbability n) (planeProbability n) := by
  refine ⟨rotatePlane_measurable e,?_⟩
  rw [planeProbability,Measure.map_smul]
  congr 1
  rw [rawPlaneMeasure,Measure.map_map (rotatePlane_measurable e) planeFromPair_measurable,
    show rotatePlane e ∘ planeFromPair = planeFromPair ∘ rotatePair e from funext (rotatePlane_on_pairs e),
    ← Measure.map_map planeFromPair_measurable (rotatePair_measurable e),
    (rotatePair_measurePreserving e).map_eq]
  exact (rotatePlane_measurable e).aemeasurable

end
end Matrices

namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real Filter
open scoped ENNReal Topology
noncomputable section

variable {n : ℕ}

theorem sectionVolume_ball_le (l : Fin n → Fin 2) (b : Body)
    (W : Submodule ℝ (RealVector n)) :
    sectionVolume l .ball W ≤ sectionVolume l b W := by
  by_cases h : ∃ Q : Matrix (Fin n) (Fin n) ℝ, Qᵀ*Q = 1 ∧ sectionSpan l Q = W
  · obtain ⟨Q,hq,rfl⟩ := h
    rw [sectionVolume_eq _ _ hq,sectionVolume_eq _ _ hq,orthogonalSection_ball _ hq]
    exact measureReal_mono (ball_subset_orthogonalSection l hq b _)
      (isBounded_closedBall.subset (orthogonalSection_subset_ball l hq b zero_le_one)).measure_lt_top.ne
  · simp [sectionVolume,h]

theorem planeAverage_section_pos (hn : 2 ≤ n) {l : Fin n → Fin 2} {i j : Fin n}
    (hij : i ≠ j) (hl : {k | l k = 0} = {i,j}) (b : Body) :
    0 < planeAverage (sectionVolume l b) := by
  have : IsProbabilityMeasure (planeProbability n) := planeProbability_isProbability hn
  have hi (c : Body) :
      Integrable (fun P : PlaneSpace n => sectionVolume l c P.carrier) (planeProbability n) := by
    refine (integrable_const (volume.real (closedBall (0 : SectionSpace l) (n+1:ℝ)))).mono'
      (planeFromPair_weight_measurable _ (continuousAt_planeVolume hij hl c)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun P => by rw [Real.norm_eq_abs]; exact sectionVolume_bound l c _
  have h := integral_mono (hi .ball) (hi b) (fun P => sectionVolume_ball_le _ b P.carrier)
  rw [← planeAverage_eq_integral hn _ (sectionVolume_nonneg l .ball) (continuousAt_planeVolume hij hl .ball),
    ← planeAverage_eq_integral hn _ (sectionVolume_nonneg l b) (continuousAt_planeVolume hij hl b),
    planeAverage_section_ball hn hij hl] at h
  exact (planeBall_pos _).trans_le h

theorem planeConstant_pos (hn : 2 < n) : 0 < planeConstant n := by
  have h₁ := planeBall_pos n
  have h₂ := planeBall_pos (n-1)
  have h₃ : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have h₄ := realZetaNat_pos (n := n-1) (by omega)
  have h₅ := realZetaNat_pos (n := n) (by omega)
  unfold planeConstant
  positivity

end
end Matrices
