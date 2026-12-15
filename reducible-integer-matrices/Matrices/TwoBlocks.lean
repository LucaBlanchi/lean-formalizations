module

public import Matrices.GapCoordinates

@[expose] public section


namespace Matrices
noncomputable section

/-- Use total log determinant and first block log determinant as the two
remaining variables, in addition to the internal gaps. -/
def twoBlocks (k l : ℕ) :
    ((Fin (k+1) → ℝ) × (Fin (l+1) → ℝ)) ≃ₗ[ℝ]
    ((ℝ × ℝ) × (Fin k → ℝ) × (Fin l → ℝ)) where
  toFun p := (((gapCoordinates k p.1).1 + (gapCoordinates l p.2).1,
    (gapCoordinates k p.1).1), (gapCoordinates k p.1).2, (gapCoordinates l p.2).2)
  invFun q := ((gapCoordinates k).symm (q.1.2, q.2.1),
    (gapCoordinates l).symm (q.1.1 - q.1.2, q.2.2))
  left_inv p := by
    simp only [add_sub_cancel_left, Prod.mk.eta, LinearEquiv.symm_apply_apply]
  right_inv q := by
    simp only [LinearEquiv.apply_symm_apply, add_sub_cancel, Prod.mk.eta]
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    exact congrArg (fun z => ((z, _), _, _)) (add_add_add_comm _ _ _ _)
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, ← smul_add]
    rfl
end
end Matrices
