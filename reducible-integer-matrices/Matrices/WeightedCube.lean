module

public import Matrices.WeightedCokerLattice
public import Matrices.MatrixCube
public import Matrices.MatrixMeasure
public import Matrices.IntegralEquiv
public import Matrices.TransportVolume

@[expose] public section


namespace Matrices
open MeasureTheory Submodule Metric Module Matrix
open scoped ENNReal Matrix.Norms.Elementwise
noncomputable section

variable {ι κ E : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : Matrix ι κ ℝ ≃ₗ[ℝ] E)

def weightedBlockEquiv : Matrix ι κ ℤ ≃ weightedBlockLattice e :=
  (integralBlockEquiv ι κ).trans
    (Equiv.subtypeEquiv e.toEquiv fun X => (mem_weightedBlockLattice e X).symm)

theorem weightedCube_fundamental :
    IsAddFundamentalDomain (weightedBlockLattice e).toAddSubgroup (e '' matrixCube ι κ) volume := by
  let _ : BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))
  have hm := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  apply exactCell_fundamental _ (hm.measurableSet_image' (matrixCube_measurable ι κ))
  intro x
  obtain ⟨X,rfl⟩ := e.surjective x
  obtain ⟨z,hz,hz'⟩ := matrixCube_exact ι κ X
  refine ⟨⟨e z.val,(mem_weightedBlockLattice e z.val).mpr z.property⟩, ?_, ?_⟩
  · exact ⟨z.val+X,hz,map_add e _ _⟩
  · rintro ⟨y,hy⟩ ⟨Y,hY,he⟩
    obtain ⟨Z,rfl⟩ := e.surjective y
    have hh : Y = Z + X := e.injective (he.trans (map_add e Z X).symm)
    have hZ : Z ∈ integralBlock ι κ := (mem_weightedBlockLattice e Z).mp hy
    rw [hh] at hY
    have h := hz' ⟨Z,hZ⟩ hY
    exact Subtype.ext (congrArg e (congrArg Subtype.val h))

omit [DecidableEq ι] [DecidableEq κ] in
theorem matrix_vec_volume :
    MeasurePreserving (matrix_vec_equiv (ι := ι) (κ := κ)) (matrixVolume ι κ) volume := by
  have hm : Measurable (matrix_vec_equiv (ι := ι) (κ := κ)) :=
    Measurable.of_eval fun _ => Matrix.measurable_apply
  refine ⟨hm, Eq.symm ?_⟩
  rw [volume_pi]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : matrix_vec_equiv ⁻¹' (Set.univ.pi s) =
      {X : Matrix ι κ ℝ | ∀ i j, X i j ∈ s (j,i)} := by
    ext X
    simp [Set.mem_pi]
    rw [forall_comm]
    rfl
  rw [he, matrixVolume_box ι κ (fun i j => s (j,i)), Fintype.prod_prod_type, Finset.prod_comm]

variable {R : Matrix ι ι ℝ} {S : Matrix κ κ ℝ}
    (hR : IsUnit R.det) (hS : IsUnit S.det)

theorem weightedMatrix_map_volume :
    Measure.map (weightedMatrixEquiv hR hS) (matrixVolume ι κ) =
      ENNReal.ofReal ((|R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι)⁻¹) • volume := by
  let _ : BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))
  have hp := (PiLp.volume_preserving_toLp (κ × ι)).comp
    (matrix_vec_volume (ι := ι) (κ := κ))
  ext t ht
  have hm : Measurable (weightedMatrixEquiv hR hS) := (weightedMatrixEquiv hR hS).toContinuousLinearEquiv.toHomeomorph.measurable
  rw [Measure.map_apply hm ht, Measure.smul_apply, smul_eq_mul]
  let f := WithLp.toLp 2 ∘ (matrix_vec_equiv (ι := ι) (κ := κ))
  change matrixVolume ι κ (matrix_transport R S ⁻¹' (f ⁻¹' t)) = _
  rw [matrix_transport_preimage _ hR.ne_zero hS.ne_zero, hp.measure_preimage ht.nullMeasurableSet]

theorem weightedMatrix_lintegral (G : EuclideanSpace ℝ (κ × ι) → ℝ≥0∞) :
    (∫⁻ X in matrixCube ι κ, G (weightedMatrixEquiv hR hS X) ∂matrixVolume ι κ) =
      ENNReal.ofReal ((|R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι)⁻¹) *
        ∫⁻ x in weightedMatrixEquiv hR hS '' matrixCube ι κ, G x := by
  let _ : BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))
  have hm : MeasurableEmbedding (weightedMatrixEquiv hR hS) :=
    (weightedMatrixEquiv hR hS).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hh := hm.measurableSet_image' (matrixCube_measurable ι κ)
  have he := Measure.restrict_map (μ := matrixVolume ι κ) hm.measurable hh
  rw [Set.preimage_image_eq _ hm.injective, weightedMatrix_map_volume, Measure.restrict_smul] at he
  rw [← hm.lintegral_map G, ← he, lintegral_smul_measure, smul_eq_mul]

end
end Matrices
