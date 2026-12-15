module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section


namespace Matrices

open MeasureTheory

/-- Lebesgue measure in the matrix entries. -/
noncomputable def matrixVolume (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Measure (Matrix ι κ ℝ) := (volume : Measure (ι → κ → ℝ))

variable (ι κ : Type*) [Fintype ι] [Fintype κ]

instance matrixVolume_isAddHaarMeasure : (matrixVolume ι κ).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure (α := fun _ : ι => κ → ℝ) (fun _ => volume)

theorem matrixVolume_box (s : ι → κ → Set ℝ) :
    matrixVolume ι κ {X | ∀ i j, X i j ∈ s i j} = ∏ i, ∏ j, volume (s i j) := by
  change volume {X : ι → κ → ℝ | ∀ i j, X i j ∈ s i j} = _
  have he : {X : ι → κ → ℝ | ∀ i j, X i j ∈ s i j} =
      Set.univ.pi (fun i => Set.univ.pi (s i)) := by
    ext x
    simp [Set.mem_pi]
  rw [he]
  simp only [volume_pi_pi]

theorem matrixVolume_unit_cube :
    matrixVolume ι κ {X | ∀ i j, X i j ∈ Set.Ico (0 : ℝ) 1} = 1 := by
  simpa [Real.volume_Ico] using matrixVolume_box ι κ (fun _ _ => Set.Ico (0 : ℝ) 1)

end Matrices
