module

public import Matrices.FrobReindex
public import Matrices.TwoBlockCountFin
public import Matrices.ConjugateCountLower

@[expose] public section


namespace Matrices
open Matrix
open scoped ENNReal

theorem twoBlockCount_ge_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (h : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) {L : ℝ} (hf : frob (h * M.map Int.cast * h⁻¹) ≤ L)
    (hz : M.toBlocks₂₁ = 0)
    (hc : IsCoprime (M.toBlocks₁₁.map (Int.castRingHom ℚ)).charpoly
      (M.toBlocks₂₂.map (Int.castRingHom ℚ)).charpoly) : 1 ≤ twoBlockCount L h := by
  classical
  refine le_trans ?_ (ENNReal.le_tsum (f := fun B : Matrix ι ι ℤ =>
    ∑' C : Matrix κ κ ℤ, twoBlockTerm L B C h) M.toBlocks₁₁)
  refine le_trans ?_ (ENNReal.le_tsum (f := fun C : Matrix κ κ ℤ =>
    twoBlockTerm L M.toBlocks₁₁ C h) M.toBlocks₂₂)
  rw [twoBlockTerm, ite_eq_left hc]
  apply conjugateCount_ge_one _ _ _ M.toBlocks₁₂
  have he := congrArg (fun N => Matrix.map N (Int.cast : ℤ → ℝ)) (fromBlocks_toBlocks M)
  simp only [hz, Matrix.fromBlocks_map, Matrix.map_zero _ (Int.cast_zero (R := ℝ))] at he
  rw [he]
  exact hf

theorem twoBlockCountFin_ge_one {k l : ℕ} (h : Matrix (Fin (k+l)) (Fin (k+l)) ℝ)
    (M : Matrix (Fin (k+l)) (Fin (k+l)) ℤ) {L : ℝ} (hf : frob (h * M.map Int.cast * h⁻¹) ≤ L) :
    let N := M.submatrix (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv
    N.toBlocks₂₁ = 0 →
    IsCoprime (N.toBlocks₁₁.map (Int.castRingHom ℚ)).charpoly
      (N.toBlocks₂₂.map (Int.castRingHom ℚ)).charpoly →
    1 ≤ twoBlockCountFin k l L h := by
  let e : Fin k ⊕ Fin l ≃ Fin (k+l) := finSumFinEquiv
  intro N hz hc
  refine twoBlockCount_ge_one (h.submatrix e e) N ?_ hz hc
  change frob (h.submatrix e e * (M.map Int.cast).submatrix e e * (h.submatrix e e)⁻¹) ≤ L
  rw [inv_submatrix_equiv, submatrix_mul_equiv, submatrix_mul_equiv, frob_submatrix_equiv]
  exact hf

end Matrices
