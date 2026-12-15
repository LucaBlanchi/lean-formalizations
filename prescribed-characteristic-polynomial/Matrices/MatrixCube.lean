module

public import Matrices.IntegralBlock
public import Matrices.ExactCell
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section


namespace Matrices

def matrixCube (ι κ : Type*) : Set (Matrix ι κ ℝ) :=
  {X | ∀ i j, X i j ∈ Set.Ico (0 : ℝ) 1}

theorem matrixCube_exact (ι κ : Type*) :
    ExactCell (integralBlock ι κ) (matrixCube ι κ) := by
  intro X
  let A : Matrix ι κ ℝ := Matrix.of fun i j => ((-⌊X i j⌋ : ℤ) : ℝ)
  have hA : A ∈ integralBlock ι κ := fun i j => ⟨-⌊X i j⌋, rfl⟩
  refine ⟨⟨A, hA⟩, ?_, ?_⟩
  · intro i j
    change ((-⌊X i j⌋ : ℤ) : ℝ) + X i j ∈ Set.Ico (0 : ℝ) 1
    rw [← Int.floor_eq_zero_iff, Int.floor_intCast_add, neg_add_cancel]
  · intro B hB
    apply Subtype.ext
    ext i j
    obtain ⟨z, hz⟩ := B.property i j
    have hc : B.val i j + X i j ∈ Set.Ico (0 : ℝ) 1 := hB i j
    rw [← hz, ← Int.floor_eq_zero_iff, Int.floor_intCast_add] at hc
    exact hz.symm.trans (congrArg (fun a : ℤ => (a : ℝ)) (eq_neg_of_add_eq_zero_left hc))

theorem matrixCube_measurable (ι κ : Type*) [Countable ι] [Countable κ] :
    MeasurableSet (matrixCube ι κ) := by
  have he : matrixCube ι κ = ⋂ i, ⋂ j,
      (fun X : Matrix ι κ ℝ => X i j) ⁻¹' Set.Ico (0 : ℝ) 1 := by
    ext X
    simp [matrixCube]
  rw [he]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    Matrix.measurable_apply measurableSet_Ico

end Matrices
