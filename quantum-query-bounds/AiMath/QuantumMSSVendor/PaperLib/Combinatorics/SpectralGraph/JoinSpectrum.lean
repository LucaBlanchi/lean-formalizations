/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0; original attribution retained.
-/
/- Extracted determinant lemmas from pinned Formal Papers, Apache-2.0.
Graph theory and unused block determinant corollaries omitted. -/
module
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public section
noncomputable section
open scoped Matrix
namespace Matrix
section RankOneDet

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

private lemma sum_mul_det_updateRow_eq_dotProduct_adjugate (M : Matrix n n R) (u v : n → R) :
    ∑ i : n, u i * (M.updateRow i v).det = v ⬝ᵥ (M.adjugate *ᵥ u) := by
  have hrow (i : n) : (M.updateRow i v).det = (M.adjugateᵀ *ᵥ v) i := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, adjugate_transpose]
  simp_rw [hrow, dotProduct, mulVec, dotProduct, transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Matrix determinant lemma** over an arbitrary commutative ring `R`, requiring no invertibility
assumptions on `M`:
`det (M + u ⊗ v) = det M + v ⬝ᵥ (adjugate M *ᵥ u)`. -/
theorem det_add_vecMulVec_adjugate (M : Matrix n n R) (u v : n → R) :
    (M + vecMulVec u v).det = M.det + v ⬝ᵥ (M.adjugate *ᵥ u) := by
  let D : (n → R) [⋀^n]→ₗ[R] R := detRowAlternating
  let e (s : Finset n) : R := D (s.piecewise (fun _ ↦ v) (fun i ↦ M i))
  have hexpand : (M + vecMulVec u v).det = ∑ s : Finset n, (∏ i ∈ s, u i) * e s := by
    have hm : (fun i ↦ (M + vecMulVec u v) i) = (fun i ↦ u i • v) + (fun i ↦ M i) := by
      ext i j
      simp [vecMulVec_apply, add_comm]
    refine (congrArg D hm).trans <| (D.map_add_univ _ _).trans <|
      Finset.sum_congr rfl fun s _ ↦ ?_
    convert D.map_piecewise_smul u (s.piecewise (fun _ ↦ v) fun i ↦ M i) s using 2
    exact congrArg D <| s.piecewise_congr (fun i hi ↦ by simp [hi]) fun i hi ↦ by simp [hi]
  have hterm (s : Finset n) : (∏ i ∈ s, u i) * e s =
      (if s = ∅ then M.det else 0) +
        ∑ i : n, if s = {i} then u i * (M.updateRow i v).det else 0 := by
    obtain rfl | hs := s.eq_empty_or_nonempty
    · have he0 : e ∅ = M.det := by simp only [e, Finset.piecewise_empty]; rfl
      simp [he0]
    · obtain ⟨i, rfl⟩ | ⟨i, hi, j, hj, hij⟩ := hs.exists_eq_singleton_or_nontrivial
      · have hei : e {i} = (M.updateRow i v).det := by
          refine congrArg D (funext fun k ↦ ?_)
          by_cases hk : k = i
          · subst hk; simp
          · simp [hk, Matrix.updateRow_ne]
        simp [hei, Finset.singleton_inj]
      · have hzero : e s = 0 :=
          D.map_eq_zero_of_eq _ (by simp [Finset.mem_coe.mp hi, Finset.mem_coe.mp hj]) hij
        have hne_single : ∀ k : n, s ≠ {k} := fun k hk ↦ by
          subst hk
          exact hij ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)
        simp [hzero, hs.ne_empty, hne_single]
  rw [hexpand, Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_comm]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
  rw [sum_mul_det_updateRow_eq_dotProduct_adjugate]

/-- Subtracted rank-one matrix determinant lemma over an arbitrary commutative ring `R`:
`det (M - u ⊗ v) = det M - v ⬝ᵥ (adjugate M *ᵥ u)`. -/
theorem det_sub_vecMulVec_adjugate (M : Matrix n n R) (u v : n → R) :
    (M - vecMulVec u v).det = M.det - v ⬝ᵥ (M.adjugate *ᵥ u) := by
  rw [sub_eq_add_neg, ← neg_vecMulVec, det_add_vecMulVec_adjugate, mulVec_neg, dotProduct_neg,
    ← sub_eq_add_neg]


end RankOneDet
end Matrix
