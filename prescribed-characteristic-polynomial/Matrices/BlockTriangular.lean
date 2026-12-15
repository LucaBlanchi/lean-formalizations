module

public import Matrices.BlockRecursion
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


namespace Matrices

abbrev BlockMat {r : ℕ} (m : Fin r → ℕ) (K : Type*) :=
  ∀ i j, Matrix (Fin (m i)) (Fin (m j)) K

abbrev BlockIndex {r : ℕ} (m : Fin r → ℕ) := Σ i, Fin (m i)

variable {r : ℕ} {m : Fin r → ℕ} {K : Type*} [CommRing K]

def blockMul (U M : BlockMat m K) : BlockMat m K :=
  fun i j => ∑ k, U i k * M k j

def flattenBlock (U : BlockMat m K) : Matrix (BlockIndex m) (BlockIndex m) K :=
  Matrix.of fun i j => U i.1 j.1 i.2 j.2

def unpackBlock (A : Matrix (BlockIndex m) (BlockIndex m) K) : BlockMat m K :=
  fun i j => Matrix.of fun a b => A ⟨i,a⟩ ⟨j,b⟩

def blockOne (m : Fin r → ℕ) (K : Type*) [CommRing K] : BlockMat m K :=
  unpackBlock (1 : Matrix (BlockIndex m) (BlockIndex m) K)

omit [CommRing K] in
theorem flattenBlock_injective : Function.Injective (flattenBlock (m := m) (K := K)) := by
  intro U V h
  exact congrArg unpackBlock h

theorem flattenBlock_mul (U M : BlockMat m K) :
    flattenBlock (blockMul U M) = flattenBlock U * flattenBlock M := by
  ext i j
  simp only [flattenBlock, Matrix.of_apply, blockMul, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_sigma]

variable {U M : BlockMat m K}

theorem blockMul_upper (hU : ∀ i j, j < i → U i j = 0) (hM : ∀ i j, j < i → M i j = 0)
    (i j : Fin r) (hij : j < i) : blockMul U M i j = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k < i
  · rw [hU _ _ hk, Matrix.zero_mul]
  · rw [hM _ _ (hij.trans_le (le_of_not_gt hk)), Matrix.mul_zero]

theorem blockMul_diag (hU : ∀ i j, j < i → U i j = 0) (hM : ∀ i j, j < i → M i j = 0)
    (i : Fin r) : blockMul U M i i = U i i * M i i := by
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
  intro k _ hki
  rcases lt_or_gt_of_ne hki with hk | hk
  · rw [hU _ _ hk, Matrix.zero_mul]
  · rw [hM _ _ hk, Matrix.mul_zero]

theorem blockMul_unit_diag (hU : ∀ i j, j < i → U i j = 0) (hM : ∀ i j, j < i → M i j = 0)
    (hdU : ∀ i, U i i = 1) (hdM : ∀ i, M i i = 1) (i : Fin r) :
    blockMul U M i i = 1 := by
  rw [blockMul_diag hU hM, hdU, hdM, Matrix.one_mul]

theorem blockOne_diag (m : Fin r → ℕ) (K : Type*) [CommRing K] (i : Fin r) :
    blockOne m K i i = 1 := by
  ext a b
  simp [blockOne, unpackBlock, Matrix.one_apply]

theorem flattenBlock_unit_det (hU : ∀ i j, j < i → U i j = 0) (hd : ∀ i, U i i = 1) :
    (flattenBlock U).det = 1 := by
  have ht : (flattenBlock U).BlockTriangular Sigma.fst := by
    intro i j h
    change U i.1 j.1 i.2 j.2 = 0
    rw [hU _ _ h]; rfl
  have hb (i : Fin r) : (flattenBlock U).toSquareBlock Sigma.fst i = 1 := by
    ext a b
    obtain ⟨⟨j,x⟩,hj⟩ := a
    obtain ⟨⟨k,y⟩,hk⟩ := b
    change j = i at hj
    change k = i at hk
    subst j k
    simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.toBlock, flattenBlock,
      Matrix.one_apply, hd, Subtype.ext_iff]
  rw [ht.det_fintype]
  simp [hb]

theorem block_upper_inverse (hU : ∀ i j, j < i → U i j = 0) (hd : ∀ i, U i i = 1) :
    ∃ V : BlockMat m K, (∀ i j, j < i → V i j = 0) ∧ (∀ i, V i i = 1) ∧
      blockMul U V = blockOne m K ∧ blockMul V U = blockOne m K := by
  let A := flattenBlock U
  have ht : A.BlockTriangular Sigma.fst := by
    intro i j h
    change U i.1 j.1 i.2 j.2 = 0
    rw [hU _ _ h]; rfl
  have hu : IsUnit A.det := by rw [show A.det = 1 from flattenBlock_unit_det hU hd]; simp
  let : Invertible A := (A.isUnit_iff_isUnit_det.mpr hu).invertible
  have hti := Matrix.blockTriangular_inv_of_blockTriangular ht
  let V := unpackBlock A⁻¹
  have hv : ∀ i j, j < i → V i j = 0 := by
    intro i j h
    ext a b
    exact hti (i := ⟨i,a⟩) (j := ⟨j,b⟩) h
  have hright : blockMul U V = blockOne m K := by
    apply flattenBlock_injective
    rw [flattenBlock_mul]
    exact A.mul_nonsing_inv hu
  refine ⟨V,hv,?_,hright,?_⟩
  · intro i
    have H := blockMul_diag hU hv i
    rw [hright, blockOne_diag, hd, Matrix.one_mul] at H
    exact H.symm
  · apply flattenBlock_injective
    rw [flattenBlock_mul]
    exact A.nonsing_inv_mul hu

/-- Conjugation by an upper unitriangular block matrix preserves the diagonal,
and the remaining entries satisfy the recursion in order of separation. -/
theorem block_conjugation (hU : ∀ i j, j < i → U i j = 0)
    (hd : ∀ i, U i i = 1) (hM : ∀ i j, j < i → M i j = 0) :
    ∃ V N : BlockMat m K,
      blockMul U V = blockOne m K ∧ blockMul V U = blockOne m K ∧
      N = blockMul (blockMul U M) V ∧ (∀ i j, j < i → N i j = 0) ∧
      (∀ i, N i i = M i i) ∧
      ∀ i j, i < j → N i j = M i j + U i j * M j j - M i i * U i j +
        ∑ k ∈ Finset.Ioo i j, (U i k * M k j - N i k * U k j) := by
  obtain ⟨V,hV,_,hr,hl⟩ := block_upper_inverse hU hd
  let N := blockMul (blockMul U M) V
  have hN := blockMul_upper (blockMul_upper hU hM) hV
  have he : blockMul U M = blockMul N U := by
    apply flattenBlock_injective
    unfold N
    rw [flattenBlock_mul (blockMul (blockMul U M) V), flattenBlock_mul (blockMul U M),
        Matrix.mul_assoc, ← flattenBlock_mul V U, hl]
    exact (Matrix.mul_one _).symm
  have hm : ∀ i j, (∑ k, U i k * M k j) = ∑ k, N i k * U k j :=
    fun i j => congrFun (congrFun he i) j
  exact ⟨V, N, hr, hl, rfl, hN, block_recursion_diag hU hM hN hd hm,
    fun _ _ h => block_recursion hU hM hN hd hm h⟩

end Matrices
