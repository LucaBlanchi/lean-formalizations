module

public import Matrices.RationalFlagBasis
public import Matrices.IntegerBasisDet
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section


/-! Realizing a rational flag by the columns of one integral unimodular matrix. -/
namespace Matrices
open Matrix Module Submodule

theorem adapted_unimodular {n r : ℕ} (P : Fin (r+1) → Submodule ℚ (Fin n → ℚ))
    (hP : Monotone P) (h0 : P 0 = ⊥) (ht : P (Fin.last r) = ⊤) :
    ∃ (γ : GL (Fin n) ℤ) (level : Fin n → Fin r), ∀ i : Fin (r+1),
      span ℚ ((fun j k => (γ k j : ℚ)) '' {j | (level j).val < i.val}) = P i := by
  obtain ⟨α,hα,b,level,hb⟩ := rational_flag_basis P hP h0 ht
  have hc : Fintype.card α = n := by
    rw [← finrank_eq_card_basis b, finrank_eq_card_basis (Pi.basisFun ℤ (Fin n)), Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq hc
  let c := b.reindex e
  refine ⟨GeneralLinearGroup.mk'' _ (integer_basis_det_unit c), level ∘ e.symm, fun i => ?_⟩
  rw [← hb i]
  congr 1
  change (castRatVec (Fin n) ∘ c) '' {j | (level (e.symm j)).val < i.val} =
    (castRatVec (Fin n) ∘ b) '' {j | (level j).val < i.val}
  ext x
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨e.symm j,hj,by simp [c]⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨e j, by simpa using hj, by simp [c]⟩

end Matrices
