module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Block
public import Matrices.FrobEntry
public import Mathlib.Tactic

@[expose] public section

namespace Matrices
open Matrix

/-- The lower block chart represents a complex structure without singular value coordinates. -/
theorem complex_orbit_chart {a : ℕ} (X Y Z : Matrix (Fin a) (Fin a) ℝ)
    (hYZ : Y * Z = 1) (hZY : Z * Y = 1) :
    let L := fromBlocks (1 : Matrix (Fin a) (Fin a) ℝ) 0 X Y
    let R := fromBlocks (1 : Matrix (Fin a) (Fin a) ℝ) 0 (-Z * X) Z
    let J := fromBlocks (0 : Matrix (Fin a) (Fin a) ℝ) (-1) 1 0
    L * R = 1 ∧ R * L = 1 ∧
      L * J * R = fromBlocks (Z * X) (-Z) (Y + X * Z * X) (-X * Z) := by
  dsimp
  constructor
  · simp [fromBlocks_multiply, ← mul_assoc, hYZ]
  constructor
  · simp [fromBlocks_multiply, hZY]
  · simp [fromBlocks_multiply, mul_assoc]

end Matrices

namespace Matrices
open Matrix

/-- The determinant in the real chart is the determinant of its lower right block. -/
theorem complex_orbit_chart_det {a : ℕ} (X Y : Matrix (Fin a) (Fin a) ℝ) :
    (fromBlocks (1 : Matrix (Fin a) (Fin a) ℝ) 0 X Y).det = Y.det := by
  rw [det_fromBlocks_zero₁₂, det_one, one_mul]

/-- The real form of a complex matrix commutes with the standard complex structure. -/
theorem complex_centralizer_blocks {a : ℕ} (U V : Matrix (Fin a) (Fin a) ℝ) :
    fromBlocks U (-V) V U * fromBlocks (0 : Matrix (Fin a) (Fin a) ℝ) (-1) 1 0 =
      fromBlocks (0 : Matrix (Fin a) (Fin a) ℝ) (-1) 1 0 * fromBlocks U (-V) V U := by
  simp [fromBlocks_multiply]

end Matrices

namespace Matrices
open Matrix

/-- The physical test bounds every inverse coordinate on the chart. -/
theorem complex_orbit_inverse_bound {a : ℕ} (X Y Z : Matrix (Fin a) (Fin a) ℝ)
    {α β T : ℝ} (hβ : β ≠ 0)
    (h : frob (α • (1 : Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) ℝ) +
      β • fromBlocks (Z * X) (-Z) (Y + X * Z * X) (-X * Z)) ≤ T) :
    ∀ i j, |Z i j| ≤ T / |β| := by
  intro i j
  have he := (frob_entry (α • (1 : Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) ℝ) +
      β • fromBlocks (Z * X) (-Z) (Y + X * Z * X) (-X * Z))
      (Sum.inl i) (Sum.inr j)).trans h
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Sum.inl_ne_inr, ite_false, smul_eq_mul, mul_zero, zero_add,
    fromBlocks_apply₁₂, Matrix.neg_apply, mul_neg, abs_neg, abs_mul] at he
  exact (le_div_iff₀ (abs_pos.mpr hβ)).mpr (by nlinarith)

end Matrices

namespace Matrices
open Matrix

/-- Commutation with the standard complex structure characterizes complex-linear blocks. -/
theorem complex_centralizer_iff {a : ℕ} (U V W H : Matrix (Fin a) (Fin a) ℝ) :
    fromBlocks U V W H * fromBlocks (0 : Matrix (Fin a) (Fin a) ℝ) (-1) 1 0 =
      fromBlocks (0 : Matrix (Fin a) (Fin a) ℝ) (-1) 1 0 * fromBlocks U V W H ↔
    H = U ∧ W = -V := by
  simp only [fromBlocks_multiply, mul_zero, zero_mul, mul_one, one_mul,
    mul_neg, neg_mul, zero_add, add_zero, fromBlocks_inj]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨h₃, by simpa using congrArg Neg.neg h₁.symm⟩
  · rintro ⟨rfl,rfl⟩
    simp

end Matrices
