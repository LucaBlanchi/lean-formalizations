module

public import Matrices.RationalHeightLower

@[expose] public section


namespace Matrices

variable {n : ℕ}

noncomputable def numericW (a : Fin n → ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  a i • EuclideanSpace.basisFun (Fin n) ℝ i

noncomputable def numericV (a : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) := ∑ i, u i j • numericW a i

variable {a : Fin n → ℝ} {u : Fin n → Fin n → ℝ}

theorem numericW_norm (ha : ∀ i, 0 < a i) (i : Fin n) : ‖numericW a i‖ = a i := by
  rw [numericW, norm_smul, OrthonormalBasis.norm_eq_one, mul_one, Real.norm_of_nonneg (ha i).le]

theorem numericV_apply (i j : Fin n) : numericV a u j i = a i * u i j := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  change b.repr (numericV a u j) i = _
  rw [OrthonormalBasis.repr_apply_apply, numericV, inner_sum, Finset.sum_eq_single i]
  · change inner ℝ (b i) (u i j • a i • b i) = _
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.norm_eq_one, one_pow, mul_one, mul_comm]
  · intro l _ hli
    change inner ℝ (b i) (u l j • a l • b l) = _
    rw [real_inner_smul_right, real_inner_smul_right, b.orthonormal.2 hli.symm, mul_zero, mul_zero]
  · simp

theorem numeric_reduced_frame (ha : ∀ i, 0 < a i)
    (hd : ∀ i, u i i = 1) (hl : ∀ i j, j < i → u i j = 0)
    (hu : ∀ i j, i < j → |u i j| ≤ 1/2)
    (hg : ∀ i j : Fin n, j.val = i.val + 1 → Real.sqrt 3 / 2 * a i ≤ a j) :
    ReducedFrame (numericV a u) (numericW a) u := by
  refine ⟨fun i => norm_pos_iff.mp ((ha i).trans_eq (numericW_norm ha i).symm),?_,
    hd,hl,hu,fun _ => rfl,?_⟩
  · intro i j hij
    rw [numericW, numericW, real_inner_smul_left, real_inner_smul_right,
      (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.2 hij, mul_zero, mul_zero]
  · intro i j hij
    rw [numericW_norm ha, numericW_norm ha]
    exact hg i j hij

theorem numericV_independent (h : ReducedFrame (numericV a u) (numericW a) u) :
    LinearIndependent ℝ (numericV a u) := by
  apply Matrix.linearIndependent_of_det_gram_ne_zero
  rw [h.det_gram finrank_euclideanSpace_fin]
  exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => norm_ne_zero_iff.mpr (h.nz i))

end Matrices
