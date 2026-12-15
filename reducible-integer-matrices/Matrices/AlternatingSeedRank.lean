module

public import Matrices.AlternatingSeed

@[expose] public section

namespace Matrices
open Matrix Submodule Module
noncomputable section
variable {b : ℕ}

theorem altSeedForm_rank (u : AltSeed b) :
    finrank ℚ (alternatingSupport (altSeedForm u)) = 4 := by
  rw [alternatingSupport_dim]
  apply le_antisymm
  · rw [altSeedForm,Matrix.map_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · refine le_trans ?_ (Matrix.rank_submatrix_le _ altTop altTop)
    have hd : (((altSeedForm u).map (Int.castRingHom ℚ)).submatrix altTop altTop).det ≠ 0 := by
      change ((Int.castRingHom ℚ).mapMatrix ((altSeedForm u).submatrix altTop altTop)).det ≠ 0
      rw [← RingHom.map_det]
      exact Int.cast_ne_zero.mpr (altSeedForm_minor u)
    rw [Matrix.rank_of_det_ne_zero hd,Fintype.card_fin]

theorem altSeedForm_singular (u : AltSeed b) : (altSeedForm u).det = 0 := by
  by_contra hn
  have hr := altSeedForm_rank u
  have hd : ((altSeedForm u).map (Int.castRingHom ℚ)).det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix (altSeedForm u)).det ≠ 0
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hn
  rw [alternatingSupport_dim,Matrix.rank_of_det_ne_zero hd,Fintype.card_fin] at hr
  omega

def altSeedSpace (u : AltSeed b) : AltSpace 6 4 := ⟨_,altSeedForm_rank u⟩

theorem altSeedSpace_eq (u : AltSeed b) :
    (altSeedSpace u).val = span ℚ (Set.range ((altSeedMatrix u).map (Int.castRingHom ℚ)).col) := by
  apply Submodule.eq_of_le_of_finrank_le
  · change alternatingSupport (altSeedForm u) ≤ _
    rw [alternatingSupport,altSeedForm,Matrix.mul_assoc,Matrix.map_mul]
    exact alternating_col_span_mul _ _
  · rw [← Matrix.rank_eq_finrank_span_cols,(altSeedSpace u).property]
    exact Matrix.rank_le_width _

theorem altSeedForm_bound (u : AltSeed b) : IntEntryBound (64*b^2) (altSeedForm u) := by
  have hj (k l) : |(altSymplectic k l : ℝ)| ≤ 1 := by
    fin_cases k <;> fin_cases l <;> norm_num [altSymplectic]
  intro i j
  simp only [altSeedForm,Matrix.mul_apply,transpose_apply,Int.cast_sum,Int.cast_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k : Fin 4, (4*(2*(b:ℝ)))*(2*b) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      apply mul_le_mul _ (altSeedMatrix_bound u _ _) (abs_nonneg _) (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _l : Fin 4, 2*(b:ℝ) := by
          apply Finset.sum_le_sum
          intro l _
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hj _ _)).trans (altSeedMatrix_bound u _ _)
        _ = _ := by simp
    _ = _ := by simp; ring

end
end Matrices
