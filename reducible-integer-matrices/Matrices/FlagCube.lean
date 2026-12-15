module

public import Matrices.FlagSumIntegral

@[expose] public section


namespace Matrices
open MeasureTheory

/-- On real rectangular matrices use the ordinary product of entry volumes. -/
noncomputable scoped instance matrixMeasureSpace (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasureSpace (Matrix ι κ ℝ) :=
  inferInstanceAs (MeasureSpace (ι → κ → ℝ))

theorem matrixVolume_eq_volume (ι κ : Type*) [Fintype ι] [Fintype κ] :
    matrixVolume ι κ = (volume : Measure (Matrix ι κ ℝ)) := rfl

variable {r : ℕ} (m : Fin r → ℕ)

def flagCube : Set (∀ a, UpperEntries m ℝ a) :=
  {x | ∀ a, x a ∈ matrixCube (Fin (m a.val.1)) (Fin (m a.val.2))}

theorem flagCube_eq_pi : flagCube m = Set.univ.pi
    (fun a : UpperPair r => matrixCube (Fin (m a.val.1)) (Fin (m a.val.2))) := by
  ext x
  simp [flagCube, Set.mem_pi]

theorem flagCube_measurable : MeasurableSet (flagCube m) := by
  rw [flagCube_eq_pi]
  exact MeasurableSet.univ_pi fun _ => matrixCube_measurable _ _

theorem flagCubeMeasure_pi :
    Measure.pi (flagCubeMeasure m) = volume.restrict (flagCube m) := by
  let _ : ∀ a, SigmaFinite (volume : Measure (UpperEntries m ℝ a)) := fun a =>
    inferInstanceAs (SigmaFinite (volume : Measure (Fin (m a.val.1) → Fin (m a.val.2) → ℝ)))
  rw [flagCube_eq_pi, volume_pi, Measure.restrict_pi_pi]
  rfl

theorem volume_flagCube : volume (flagCube m) = 1 := by
  rw [← Measure.restrict_apply_univ, ← flagCubeMeasure_pi]
  exact measure_univ

end Matrices
