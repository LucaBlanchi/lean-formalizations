module

public import Matrices.MatrixMeasure
public import Matrices.FrobEntry
public import Matrices.TransportVolume
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

@[expose] public section


namespace Matrices
open MeasureTheory
open scoped Matrix.Norms.Elementwise ENNReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem frob_smul (A : Matrix ι κ ℝ) (r : ℝ) :
    frob (r • A) = |r| * frob A := by
  unfold frob
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

theorem measurable_frob_ball (ι κ : Type*) [Fintype ι] [Fintype κ] (R : ℝ) :
    MeasurableSet {A : Matrix ι κ ℝ | frob A ≤ R} := by
  apply measurableSet_le _ measurable_const
  unfold frob
  apply Real.continuous_sqrt.measurable.comp
  apply Finset.measurable_fun_sum
  intro i _
  apply Finset.measurable_fun_sum
  intro j _
  exact Matrix.measurable_apply.pow_const 2

private theorem scale_preimage {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] {L : ℝ} (hL : 0 < L) (K : Set V) :
    μ ((fun X => L⁻¹ • X) ⁻¹' K) = ENNReal.ofReal L ^ Module.finrank ℝ V * μ K := by
  rw [Measure.addHaar_preimage_smul μ (inv_ne_zero hL.ne'), inv_pow, inv_inv,
    abs_of_pos (pow_pos hL _), ENNReal.ofReal_pow hL.le]

theorem frob_volume (ι κ : Type*) [Fintype ι] [Fintype κ] {L : ℝ} (hL : 0 < L) :
    matrixVolume ι κ {X | frob X ≤ L} =
    ENNReal.ofReal L ^ (Fintype.card ι * Fintype.card κ) *
      matrixVolume ι κ {X | frob X ≤ 1} := by
  have he : {X : Matrix ι κ ℝ | frob X ≤ L} =
      (fun X => L⁻¹ • X) ⁻¹' {X | frob X ≤ 1} := by
    ext X
    simp [frob_smul, abs_of_pos hL, inv_mul_le_iff₀ hL]
  let hB : BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))
  rw [he, @scale_preimage (Matrix ι κ ℝ) _ _ _ _ hB (matrixVolume ι κ)
    (matrixVolume_isAddHaarMeasure ι κ) L hL, Module.finrank_matrix,
    Module.finrank_self, mul_one]
end Matrices
