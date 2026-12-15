module

public import Matrices.GapCoordinates

@[expose] public section


namespace Matrices
noncomputable section

/-- Only r−1 logarithms remain after fixing the total log determinant. -/
def flagLogs (n : ℕ) : (Fin (n+1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin n → ℝ) where
  toFun x := (∑ i, x i, fun j => x j.succ)
  invFun p := Fin.cons (p.1 - ∑ i, p.2 i) p.2
  left_inv x := by
    funext i
    cases i using Fin.cases with
    | zero => simp [Fin.sum_univ_succ]
    | succ i => simp
  right_inv p := by simp [Fin.sum_univ_succ]
  map_add' x y := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rfl
  map_smul' c x := by
    simp only [Pi.smul_apply, ← Finset.smul_sum, RingHom.id_apply]
    rfl

/-- Simultaneous coordinates for all blocks with possibly different dimensions. -/
def flagCoordinates {n : ℕ} (d : Fin (n+1) → ℕ) :
    ((i : Fin (n+1)) → Fin (d i + 1) → ℝ) ≃ₗ[ℝ]
    (ℝ × (Fin n → ℝ)) × ((i : Fin (n+1)) → Fin (d i) → ℝ) where
  toFun x := (flagLogs n (fun i => (gapCoordinates (d i) (x i)).1),
    fun i => (gapCoordinates (d i) (x i)).2)
  invFun p i := (gapCoordinates (d i)).symm ((flagLogs n).symm p.1 i, p.2 i)
  left_inv x := by simp only [LinearEquiv.symm_apply_apply, Prod.mk.eta]
  right_inv p := by simp only [LinearEquiv.apply_symm_apply, Prod.mk.eta]
  map_add' x y := by
    simp only [Pi.add_apply, map_add, Prod.fst_add, Prod.snd_add]
    rw [← Pi.add_def, map_add]
    rfl
  map_smul' c x := by
    simp only [Pi.smul_apply, map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    rw [← Pi.smul_def, map_smul]
    rfl
end
end Matrices
