module

public import Matrices.MatrixEuclideanEquiv
public import Matrices.FlagDiagonalCoprime
public import Matrices.FlagLevelRank

@[expose] public section


namespace Matrices
open Matrix Submodule Module
variable {n r : ℕ}

theorem changed_columns_span {G : Matrix (Fin n) (Fin n) ℝ}
    (hu : IsUnit G) (W : Submodule ℚ (Fin n → ℚ)) (s : Fin n → ℕ) (a : ℕ)
    (hk : finrank ℚ W = Fintype.card {j // s j < a})
    (γ : GL (Fin n) ℤ) (y : Fin n → EuclideanSpace ℝ (Fin n))
    (hb : ∀ j, s j < a → y j ∈ (euclideanSpan W).map (matrixEuclideanEquiv hu).toLinearMap)
    (hγ : ∀ i j, y j i = (G * (integralGLMap n γ).val) i j) :
    span ℚ ((fun j i => (γ i j : ℚ)) '' {j | s j < a}) = W := by
  let c (j : Fin n) := fun i => (γ i j : ℚ)
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change c j ∈ W
    obtain ⟨x,hx,hb'⟩ := hb j hj
    let z := (euclideanCoordinates n).symm (rationalToReal n (c j))
    have hz : euclideanCoordinates n z = (integralGLMap n γ).val.col j := by
      rw [show euclideanCoordinates n z = _ from
        (euclideanCoordinates n).apply_symm_apply (rationalToReal n (c j))]
      funext i
      change ((γ i j : ℚ) : ℝ) = (γ i j : ℝ)
      simp
    have he : x = z := by
      apply (matrixEuclideanEquiv hu).injective
      change (matrixEuclideanEquiv hu).toLinearMap x = _
      rw [hb']
      apply (euclideanCoordinates n).injective
      change euclideanCoordinates n (y j) = G *ᵥ euclideanCoordinates n z
      rw [hz]
      exact funext fun i => hγ i _
    apply (rationalToReal_mem_realSpan W).mp
    rw [he] at hx
    change euclideanCoordinates n z ∈ realSpan W at hx
    simpa only [z,ContinuousLinearEquiv.apply_symm_apply] using hx
  · let Q := GeneralLinearGroup.map (Int.castRingHom ℚ) γ
    have hv : LinearIndependent ℚ c := by
      apply (Matrix.mulVec_injective_iff (M := Q.val)).mp
      have hh : Function.LeftInverse ((Q⁻¹).val.mulVec) Q.val.mulVec := by
        intro x
        rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
      exact hh.injective
    exact (hk.trans (finrank_prefix_span hv s a).symm).le

theorem flagLevel_card_lt (m : Fin r → ℕ) (a : ℕ) :
    Fintype.card {j // (flagLevel m j).val < a} = ∑ i with i.val < a, m i := by
  have hh : (∑ j, if (flagLevel m j).val < a then (1:ℕ) else 0) =
      Fintype.card {j // (flagLevel m j).val < a} := by simp [Fintype.card_subtype]
  rw [← hh,← (orderedBlockIndex m).sum_comp
    (fun j => if (flagLevel m j).val < a then (1:ℕ) else 0), Fintype.sum_sigma, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < a <;> simp [flagLevel, hi]

end Matrices
