module

public import Matrices.RotationSectionFull
public import Matrices.BinaryHarmonic

@[expose] public section


namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real Filter
open scoped ENNReal Topology
noncomputable section

variable {n : ℕ}

theorem sectionVolume_nonneg (l : Fin n → Fin 2) (b : Body)
    (W : Submodule ℝ (RealVector n)) : 0 ≤ sectionVolume l b W := by
  unfold sectionVolume
  split
  · exact measureReal_nonneg
  · exact le_rfl

theorem sectionVolume_bound (l : Fin n → Fin 2) (b : Body)
    (W : Submodule ℝ (RealVector n)) :
    |sectionVolume l b W| ≤ volume.real (closedBall (0 : SectionSpace l) (n+1:ℝ)) := by
  rw [abs_of_nonneg (sectionVolume_nonneg _ _ _),sectionVolume]
  split
  · rename_i h
    apply measureReal_mono _ isBounded_closedBall.measure_lt_top.ne
    simpa only [mul_one] using orthogonalSection_subset_ball l h.choose_spec.1 b zero_le_one
  · exact measureReal_nonneg

theorem sectionVolume_ball [Nonempty (Fin n)] (l : Fin n → Fin 2) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hq : Qᵀ*Q = 1) :
    sectionVolume l .ball (sectionSpan l Q) = planeBall (Fintype.card (FlagEntry l)) := by
  have : Nonempty (FlagEntry l) := ⟨⟨(Classical.arbitrary _,Classical.arbitrary _),le_rfl⟩⟩
  have : Nontrivial (SectionSpace l) := nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace]; exact Fintype.card_pos)
  rw [sectionVolume_eq _ _ hq,orthogonalSection_ball _ hq,measureReal_def,
    Measure.addHaar_closedBall_eq_addHaar_ball,volume_unit_ball_of_finrank finrank_euclideanSpace]
  rfl

theorem harmonic_section_limit (hn : 2 < n) {l : Fin n → Fin 2} {i j : Fin n} (hij : i ≠ j)
    (hl : {k | l k = 0} = {i,j}) (b : Body) :
    Tendsto (fun X => harmonicPlanes (ratWeight (sectionVolume l b)) X / log X) atTop
      (𝓝 ((n:ℝ) * (planeConstant n * planeAverage (sectionVolume l b)))) :=
  harmonic_plane_asymptotic hn measureReal_nonneg _ (sectionVolume_nonneg l b)
    (sectionVolume_bound l b) (continuousAt_planeVolume hij hl b)

theorem sectionVolume_orthonormal_ball {l : Fin n → Fin 2} {i j : Fin n}
    (hij : i ≠ j) (hl : {k | l k = 0} = {i,j}) {u v : RealVector n}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℝ u v = 0) :
    sectionVolume l .ball (span ℝ {u,v}) = planeBall (Fintype.card (FlagEntry l)) := by
  let d := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨e,he,he'⟩ := isometry_pair ((d.orthonormal.1 i).trans hu.symm)
    ((d.orthonormal.1 j).trans hv.symm) (d.orthonormal.2 hij) ho
  have : Nonempty (Fin n) := ⟨i⟩
  have hh := sectionVolume_ball l (rotationMatrix_orthogonal e)
  rw [sectionSpan_rotation,hl,Set.image_insert_eq,Set.image_singleton] at hh
  change sectionVolume l .ball (span ℝ {e (d i),e (d j)}) = _ at hh
  rwa [he,he'] at hh

theorem planeAverage_section_ball (hn : 2 ≤ n) {l : Fin n → Fin 2} {i j : Fin n}
    (hij : i ≠ j) (hl : {k | l k = 0} = {i,j}) :
    planeAverage (sectionVolume l .ball) = planeBall (Fintype.card (FlagEntry l)) := by
  refine Eq.trans ?_ (planeAverage_const hn (planeBall_pos (Fintype.card (FlagEntry l))).le)
  unfold planeAverage
  apply congrArg (fun x : ℝ≥0∞ => x.toReal / ((n:ℝ) * planeBall n * ((n:ℝ)-1) * planeBall (n-1)))
  apply lintegral_congr
  intro u
  apply lintegral_congr
  intro v
  exact congrArg ENNReal.ofReal (sectionVolume_orthonormal_ball hij hl (norm_eq_of_mem_sphere u)
    (show ‖v.val.val‖ = 1 from norm_eq_of_mem_sphere v)
    (v.val.property _ (mem_span_singleton_self _)))

end
end Matrices
