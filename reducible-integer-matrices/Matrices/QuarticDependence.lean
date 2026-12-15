module

public import Matrices.AlternatingRank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section

namespace Matrices.Quartic
open Module Matrix Submodule

/-- If every square sample is singular, there is a common rational relation on the columns. -/
theorem dependent_samples {n : ℕ} {ι : Type} [Fintype ι] (A : Matrix ι (Fin n) ℤ)
    (hd : ∀ f : Fin n → ι, (Matrix.of fun i j => A (f i) j).det = 0) :
    ∃ c : Fin n → ℚ, c ≠ 0 ∧ ∀ i, ∑ j, (A i j:ℚ)*c j = 0 := by
  let B := A.map (Int.castRingHom ℚ)
  have hn : ¬ Function.Injective B.mulVec := by
    intro hi
    have hr : finrank ℚ (span ℚ (Set.range Bᵀ.col)) = n := by
      rw [← rank_eq_finrank_span_cols,rank_transpose,rank_eq_finrank_span_cols]
      rw [Matrix.mulVec_injective_iff, linearIndependent_iff_card_eq_finrank_span,
        Set.finrank,Fintype.card_fin] at hi
      exact hi.symm
    have he := exists_fun_fin_finrank_span_eq ℚ (Set.range Bᵀ.col)
    rw [hr] at he
    obtain ⟨f,hf,_,hl⟩ := he
    choose g hg using hf
    let C : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => A (g i) j
    let D := C.map (Int.castRingHom ℚ)
    have hdf : Dᵀ.col = f := funext hg
    have hd' : Dᵀ.det ≠ 0 := by
      apply alternating_det_ne_zero
      rw [rank_eq_finrank_span_cols,hdf,← Set.finrank]
      exact ((linearIndependent_iff_card_eq_finrank_span.mp hl).symm.trans (Fintype.card_fin _))
    apply hd'
    rw [det_transpose]
    change ((Int.castRingHom ℚ).mapMatrix C).det = 0
    rw [← RingHom.map_det,show C.det = 0 from hd g,map_zero]
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x,y,hxy,hne⟩ := hn
  refine ⟨x-y,sub_ne_zero.mpr hne,fun i => ?_⟩
  have hh : B *ᵥ (x-y) = 0 := by rw [mulVec_sub,hxy,sub_self]
  exact congrFun hh i

end Matrices.Quartic
