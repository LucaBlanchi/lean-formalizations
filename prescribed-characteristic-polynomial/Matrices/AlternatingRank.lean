module

public import Matrices.QuarticWedge
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace Matrices
open Matrix Module Submodule
variable {n r k : ℕ}

theorem alternating_of_full_rank (B : Matrix (Fin n) (Fin r) ℚ) (hb : B.rank = r) :
    Function.Injective B.mulVec := by
  rw [Matrix.mulVec_injective_iff, linearIndependent_iff_card_eq_finrank_span,
    Set.finrank, ← Matrix.rank_eq_finrank_span_cols,Fintype.card_fin,hb]

theorem alternating_det_ne_zero (B : Matrix (Fin r) (Fin r) ℚ) (hb : B.rank = r) :
    B.det ≠ 0 :=
  (B.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp
    (alternating_of_full_rank B hb))).ne_zero

theorem alternating_cancel {B : Matrix (Fin n) (Fin r) ℚ} (hb : B.rank = r)
    {C D : Matrix (Fin r) (Fin k) ℚ} (he : B * C = B * D) : C = D := by
  ext i j
  have hh : B *ᵥ C.col j = B *ᵥ D.col j := by
    rw [← col_mul_eq_mulVec_col,← col_mul_eq_mulVec_col,he]
  exact congrFun (alternating_of_full_rank B hb hh) i

theorem alternating_restrict {B : Matrix (Fin n) (Fin r) ℚ}
    {Z : Matrix (Fin r) (Fin r) ℚ} (ha : (B * Z * Bᵀ)ᵀ = -(B * Z * Bᵀ))
    (hr : (B * Z * Bᵀ).rank = r) : Zᵀ = -Z ∧ Z.det ≠ 0 := by
  have hb : B.rank = r := by
    rw [Matrix.mul_assoc] at hr
    exact le_antisymm B.rank_le_width (hr.ge.trans (Matrix.rank_mul_le_left _ _))
  have hz : Z.rank = r :=
    le_antisymm Z.rank_le_width (hr.ge.trans ((Matrix.rank_mul_le_left _ _).trans
      (Matrix.rank_mul_le_right _ _)))
  refine ⟨?_,alternating_det_ne_zero Z hz⟩
  rw [transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_neg,
    ← Matrix.neg_mul] at ha
  have hh := congrArg Matrix.transpose (alternating_cancel hb ha)
  rw [transpose_mul,transpose_mul,transpose_neg,transpose_transpose,transpose_transpose] at hh
  exact neg_injective (by rw [neg_neg]; exact (alternating_cancel hb hh).symm)

theorem alternating_col_span_mul (B : Matrix (Fin n) (Fin r) ℚ)
    (C : Matrix (Fin r) (Fin k) ℚ) :
    span ℚ (Set.range (B*C).col) ≤ span ℚ (Set.range B.col) := by
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  rw [col_mul_eq_mulVec_col,← Matrix.range_mulVecLin]
  exact ⟨C.col j,rfl⟩

theorem alternating_row_span (B : Matrix (Fin n) (Fin r) ℚ)
    (C : Matrix (Fin r) (Fin n) ℚ) (ha : (B*C)ᵀ = -(B*C))
    (hr : (B*C).rank = r) :
    span ℚ (Set.range Cᵀ.col) = span ℚ (Set.range (B*C).col) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · have hs := alternating_col_span_mul Cᵀ Bᵀ
    rw [← transpose_mul,ha] at hs
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hh := hs (subset_span (Set.mem_range_self (f := (-(B*C)).col) j))
    exact neg_mem_iff.mp hh
  · rw [← Matrix.rank_eq_finrank_span_cols,← Matrix.rank_eq_finrank_span_cols,hr]
    exact Cᵀ.rank_le_width

end Matrices
