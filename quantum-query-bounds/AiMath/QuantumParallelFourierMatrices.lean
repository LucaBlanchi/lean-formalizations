module

public import AiMath.QuantumConvolutionBasics
public import AiMath.QuantumCubeProjection
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators symmDiff

abbrev RetainedFourier (n q : ℕ) := {S : Finset (Fin n) // S ∈ cutoff n q}
abbrev MissingFourier (n q : ℕ) := {S : Finset (Fin n) // S ∉ cutoff n q}

/-- Partition of an actual Fourier-index sum, transporting the subtype
Fintype instances explicitly rather than relying on definitional equality. -/
theorem cutoff_fourier_sum_partition (n q : ℕ) (f : Finset (Fin n) → ℝ) :
    (∑ S : RetainedFourier n q, f S.val) +
      (∑ S : MissingFourier n q, f S.val) = ∑ S : Finset (Fin n), f S := by
  have h := Fintype.sum_subtype_add_sum_subtype
    (fun S : Finset (Fin n) => S ∈ cutoff n q) f
  convert h using 1
  congr 1 <;> apply Finset.sum_congr (by ext S; simp) <;> intro S hS <;> rfl

noncomputable def retainedFourierMatrix {n : ℕ} (F : Cube n → ℝ) (q : ℕ) :
    Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ :=
  (signFourierMatrix F).submatrix Subtype.val Subtype.val

noncomputable def missingFourierMatrix {n : ℕ} (F : Cube n → ℝ) (q : ℕ) :
    Matrix (MissingFourier n q) (MissingFourier n q) ℝ :=
  (signFourierMatrix F).submatrix Subtype.val Subtype.val

noncomputable def crossFourierMatrix {n : ℕ} (F : Cube n → ℝ) (q : ℕ) :
    Matrix (RetainedFourier n q) (MissingFourier n q) ℝ :=
  (signFourierMatrix F).submatrix Subtype.val Subtype.val

theorem signFourierMatrix_isHermitian {n : ℕ} (F : Cube n → ℝ) :
    (signFourierMatrix F).IsHermitian := by
  simpa [Matrix.IsHermitian] using signFourierMatrix_symmetric F

theorem retainedFourierMatrix_isHermitian {n : ℕ} (F : Cube n → ℝ) (q : ℕ) :
    (retainedFourierMatrix F q).IsHermitian :=
  (signFourierMatrix_isHermitian F).submatrix Subtype.val

theorem missingFourierMatrix_isHermitian {n : ℕ} (F : Cube n → ℝ) (q : ℕ) :
    (missingFourierMatrix F q).IsHermitian :=
  (signFourierMatrix_isHermitian F).submatrix Subtype.val

/-- Reordering the actual Fourier matrix by retained/missing characters
gives precisely the three blocks used in the deterministic proof. -/
theorem cutoff_fourier_blocks_reindex {n : ℕ} (F : Cube n → ℝ) (q : ℕ) :
    Matrix.fromBlocks (retainedFourierMatrix F q) (crossFourierMatrix F q)
      (crossFourierMatrix F q).transpose (missingFourierMatrix F q) =
    (signFourierMatrix F).submatrix
      (Equiv.sumCompl (fun S : Finset (Fin n) => S ∈ cutoff n q))
      (Equiv.sumCompl (fun S : Finset (Fin n) => S ∈ cutoff n q)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · rfl
  · exact (congrArg (fun M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ =>
      M i.val j.val) (signFourierMatrix_symmetric F))
  · rfl

/-- The actual retained/missing Fourier blocks form a symmetric involution
for every sign truth table. -/
theorem cutoff_fourier_blocks_involution {n : ℕ} (F : Cube n → ℝ) (q : ℕ)
    (hF : ∀ x, F x*F x=1) :
    let M := Matrix.fromBlocks (retainedFourierMatrix F q) (crossFourierMatrix F q)
      (crossFourierMatrix F q).transpose (missingFourierMatrix F q)
    M*M = 1 := by
  dsimp only
  rw [cutoff_fourier_blocks_reindex]
  let e := Equiv.sumCompl (fun S : Finset (Fin n) => S ∈ cutoff n q)
  rw [Matrix.submatrix_mul_equiv (signFourierMatrix F) (signFourierMatrix F) e e e,
    signFourierMatrix_involution F hF]
  exact Matrix.submatrix_one_equiv e

/-- The actual Fourier convolution matrix has the same fourth-entry mass
in every column, by the symmetric-difference permutation. -/
theorem signFourierMatrix_column_fourth_mass {n : ℕ}
    (F : Cube n → ℝ) (T : Finset (Fin n)) :
    (∑ S : Finset (Fin n), (signFourierMatrix F S T)^4) =
      ∑ S : Finset (Fin n), (fourier F S)^4 := by
  let e : Finset (Fin n) ≃ Finset (Fin n) :=
    ⟨fun S => S ∆ T, fun S => S ∆ T,
      fun S => symmDiff_symmDiff_cancel_right T S,
      fun S => symmDiff_symmDiff_cancel_right T S⟩
  simp_rw [signFourierMatrix_entry]
  exact Equiv.sum_comp e (fun S => (fourier F S)^4)

/-- Restricting an actual column to retained characters can only decrease
its fourth mass. This discharges the cross-block σ premise in the lower bound. -/
theorem crossFourierMatrix_column_fourth_mass {n : ℕ}
    (F : Cube n → ℝ) (q : ℕ) (T : MissingFourier n q) :
    (∑ S : RetainedFourier n q, (crossFourierMatrix F q S T)^4) ≤
      ∑ S : Finset (Fin n), (fourier F S)^4 := by
  have hsplit := cutoff_fourier_sum_partition n q
    (fun S => (signFourierMatrix F S T.val)^4)
  have hn : 0 ≤ ∑ S : MissingFourier n q, (signFourierMatrix F S.val T.val)^4 :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hfull := signFourierMatrix_column_fourth_mass F T.val
  change (∑ S : RetainedFourier n q, (signFourierMatrix F S.val T.val)^4) ≤ _
  linarith

/-- The cross-block fourth mass in the manuscript's scaled κ/N form. -/
theorem crossFourierMatrix_column_fourth_mass_scaled {n : ℕ}
    (F : Cube n → ℝ) (q : ℕ) (T : MissingFourier n q) :
    (∑ S : RetainedFourier n q, (crossFourierMatrix F q S T)^4) ≤
      ((2:ℝ)^n * ∑ S : Finset (Fin n), (fourier F S)^4)/(2:ℝ)^n := by
  calc
    _ ≤ ∑ S : Finset (Fin n), (fourier F S)^4 :=
      crossFourierMatrix_column_fourth_mass F q T
    _ = _ := by field_simp

#print axioms cutoff_fourier_blocks_involution
#print axioms crossFourierMatrix_column_fourth_mass

end AiMath.Quantum
