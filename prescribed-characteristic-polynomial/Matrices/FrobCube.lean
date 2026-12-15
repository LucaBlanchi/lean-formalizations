module

public import Matrices.FrobVolume
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Matrices
open Matrix Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem frob_le_of_entries {A : Matrix ι κ ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i j, |A i j| ≤ r) :
    frob A ≤ Real.sqrt (Fintype.card ι * Fintype.card κ) * r := by
  have hh : ∑ i, ∑ j, (A i j)^2 ≤ (Fintype.card ι * Fintype.card κ : ℝ) * r^2 := by
    calc
      _ ≤ ∑ _i : ι, ∑ _j : κ, r^2 := sum_le_sum fun i _ => sum_le_sum fun j _ =>
        (sq_abs (A i j)) ▸ (sq_le_sq₀ (abs_nonneg _) hr).mpr (h i j)
      _ = _ := by simp [mul_assoc]
  calc
    _ ≤ Real.sqrt ((Fintype.card ι * Fintype.card κ : ℝ) * r^2) := Real.sqrt_le_sqrt hh
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr]

theorem frob_unit_subset_cube :
    {A : Matrix ι κ ℝ | frob A ≤ 1} ⊆ {A | ∀ i j, A i j ∈ Set.Icc (-1:ℝ) 1} := by
  intro A h i j
  exact abs_le.mp ((frob_entry A i j).trans h)
end Matrices

namespace Matrices
open MeasureTheory
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem frob_unit_volume_finite :
    matrixVolume ι κ {A : Matrix ι κ ℝ | frob A ≤ 1} ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (measure_mono frob_unit_subset_cube)
  rw [matrixVolume_box]
  simp [Real.volume_Icc]
end Matrices
