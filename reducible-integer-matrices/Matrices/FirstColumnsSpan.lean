module

public import Matrices.MatrixEuclideanEquiv

@[expose] public section


namespace Matrices
open Matrix Module Submodule

theorem first_columns_span {k l : ℕ} {G : Matrix (Fin (k+l)) (Fin (k+l)) ℝ}
    (hu : IsUnit G) (W : Submodule ℚ (Fin (k+l) → ℚ)) (hk : finrank ℚ W = k)
    (b : Basis (Fin (k+l)) ℤ ((euclideanIntegerLattice (k+l)).map
      ((matrixEuclideanEquiv hu).toLinearMap.restrictScalars ℤ)))
    (hb : ∀ j : Fin k, (b (j.castAdd l) : EuclideanSpace ℝ (Fin (k+l))) ∈
      (euclideanSpan W).map (matrixEuclideanEquiv hu).toLinearMap)
    (γ : GL (Fin (k+l)) ℤ)
    (hγ : ∀ i j, (b j : EuclideanSpace ℝ (Fin (k+l))) i =
      (G * (integralGLMap (k+l) γ).val) i j) :
    span ℚ (Set.range fun j : Fin k => fun i => (γ i (j.castAdd l) : ℚ)) = W := by
  let c (j : Fin (k+l)) := fun i => (γ i j : ℚ)
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change c (j.castAdd l) ∈ W
    obtain ⟨x,hx,hb'⟩ := hb j
    let y := (euclideanCoordinates (k+l)).symm (rationalToReal (k+l) (c (j.castAdd l)))
    have hy : euclideanCoordinates (k+l) y = (integralGLMap (k+l) γ).val.col (j.castAdd l) := by
      rw [show euclideanCoordinates (k+l) y = _ from
        (euclideanCoordinates (k+l)).apply_symm_apply (rationalToReal (k+l) (c (j.castAdd l)))]
      funext i
      change ((γ i (j.castAdd l) : ℚ) : ℝ) = (γ i (j.castAdd l) : ℝ)
      simp
    have he : x = y := by
      apply (matrixEuclideanEquiv hu).injective
      change (matrixEuclideanEquiv hu).toLinearMap x = _
      rw [hb']
      apply (euclideanCoordinates (k+l)).injective
      change euclideanCoordinates (k+l) (b (j.castAdd l)) = G *ᵥ euclideanCoordinates (k+l) y
      rw [hy]
      exact funext fun i => hγ i _
    apply (rationalToReal_mem_realSpan W).mp
    rw [he] at hx
    change euclideanCoordinates (k+l) y ∈ realSpan W at hx
    simpa only [y, ContinuousLinearEquiv.apply_symm_apply] using hx
  · let Q := GeneralLinearGroup.map (Int.castRingHom ℚ) γ
    have hv : LinearIndependent ℚ c := by
      apply (Matrix.mulVec_injective_iff (M := Q.val)).mp
      have hh : Function.LeftInverse ((Q⁻¹).val.mulVec) Q.val.mulVec := by
        intro x
        rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
      exact hh.injective
    have hh := finrank_span_eq_card (hv.comp (Fin.castAdd l) (Fin.castAdd_injective _ _))
    rw [Fintype.card_fin] at hh
    exact le_of_eq (hk.trans hh.symm)

end Matrices
