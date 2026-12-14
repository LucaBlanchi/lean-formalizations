module

public import AiMath.QuantumParallelFourierMatrices
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators

theorem retainedFourier_card_pos (n q : ℕ) : 0 < Fintype.card (RetainedFourier n q) := by
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨∅, by simp [cutoff]⟩⟩

theorem fourier_partition_card (n q : ℕ) :
    Fintype.card (RetainedFourier n q) + Fintype.card (MissingFourier n q) = 2^n := by
  let e : RetainedFourier n q ⊕ MissingFourier n q ≃ Finset (Fin n) :=
    Equiv.sumCompl (fun S : Finset (Fin n) => S ∈ cutoff n q)
  have h := Fintype.card_congr e
  simpa using h

theorem fourier_partition_real_card (n q : ℕ) :
    (Fintype.card (RetainedFourier n q) : ℝ) +
      (Fintype.card (MissingFourier n q) : ℝ) = (2:ℝ)^n := by
  exact_mod_cast fourier_partition_card n q

noncomputable def retainedUniformWeight (n q : ℕ) : ℝ :=
  (Real.sqrt (Fintype.card (RetainedFourier n q) : ℝ))⁻¹

noncomputable def missingFraction (n q : ℕ) : ℝ :=
  (Fintype.card (MissingFourier n q) : ℝ)/(2:ℝ)^n

noncomputable def realFourierKappa {n : ℕ} (F : Cube n → ℝ) : ℝ :=
  (2:ℝ)^n * ∑ S : Finset (Fin n), (fourier F S)^4

theorem retainedUniformWeight_nonneg (n q : ℕ) : 0 ≤ retainedUniformWeight n q := by
  unfold retainedUniformWeight
  positivity

theorem retainedUniformWeight_sq (n q : ℕ) :
    (retainedUniformWeight n q)^2 = (Fintype.card (RetainedFourier n q) : ℝ)⁻¹ := by
  unfold retainedUniformWeight
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem retainedUniformWeight_unit (n q : ℕ) :
    (∑ _ : RetainedFourier n q, (retainedUniformWeight n q)^2) = 1 := by
  have hd : (0:ℝ) < Fintype.card (RetainedFourier n q) := by
    exact_mod_cast retainedFourier_card_pos n q
  simp only [retainedUniformWeight_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hd.ne'

theorem missingFraction_nonneg (n q : ℕ) : 0 ≤ missingFraction n q := by
  unfold missingFraction
  positivity

theorem missingFraction_lt_one (n q : ℕ) : missingFraction n q < 1 := by
  have hd : (0:ℝ) < Fintype.card (RetainedFourier n q) := by
    exact_mod_cast retainedFourier_card_pos n q
  have hp := fourier_partition_real_card n q
  unfold missingFraction
  apply (div_lt_one (by positivity : 0 < (2:ℝ)^n)).mpr
  linarith

theorem retainedFraction_eq_one_sub_missing (n q : ℕ) :
    (Fintype.card (RetainedFourier n q) : ℝ)/(2:ℝ)^n = 1-missingFraction n q := by
  have hp := fourier_partition_real_card n q
  have hN : (2:ℝ)^n ≠ 0 := by positivity
  unfold missingFraction
  field_simp
  linarith

theorem retained_missing_ratio (n q : ℕ) :
    (retainedUniformWeight n q)^2 * (Fintype.card (MissingFourier n q) : ℝ) =
      missingFraction n q/(1-missingFraction n q) := by
  have hd : (0:ℝ) < Fintype.card (RetainedFourier n q) := by
    exact_mod_cast retainedFourier_card_pos n q
  have hN : (2:ℝ)^n ≠ 0 := by positivity
  rw [← retainedFraction_eq_one_sub_missing, retainedUniformWeight_sq]
  unfold missingFraction
  field_simp [hd.ne', hN]

theorem retained_missing_ratio_bounds (n q : ℕ) (hγ : missingFraction n q ≤ 1/2) :
    missingFraction n q ≤
      (retainedUniformWeight n q)^2 * (Fintype.card (MissingFourier n q) : ℝ) ∧
    (retainedUniformWeight n q)^2 * (Fintype.card (MissingFourier n q) : ℝ) ≤
      2*missingFraction n q := by
  rw [retained_missing_ratio]
  have hγ0 := missingFraction_nonneg n q
  have hα : 0 < 1-missingFraction n q := sub_pos.mpr (missingFraction_lt_one n q)
  constructor
  · apply (le_div_iff₀ hα).mpr
    nlinarith [sq_nonneg (missingFraction n q)]
  · apply (div_le_iff₀ hα).mpr
    nlinarith [mul_nonneg hγ0 (show 0 ≤ 1-2*missingFraction n q by linarith)]

theorem realFourierKappa_nonneg {n : ℕ} (F : Cube n → ℝ) : 0 ≤ realFourierKappa F := by
  unfold realFourierKappa
  positivity

theorem cross_fourth_mass_identity {n : ℕ} (F : Cube n → ℝ) (q : ℕ) :
    (Fintype.card (MissingFourier n q) : ℝ)*(realFourierKappa F/(2:ℝ)^n) =
      missingFraction n q*realFourierKappa F := by
  unfold missingFraction
  ring

end AiMath.Quantum
