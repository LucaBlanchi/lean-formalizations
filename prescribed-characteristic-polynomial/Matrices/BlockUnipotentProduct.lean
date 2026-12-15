module

public import Matrices.BlockUnipotentCoordinates

@[expose] public section

namespace Matrices
open Matrix Finset Function
open scoped Classical
noncomputable section
variable {r : ℕ} {m : Fin r → ℕ} {R : Type*} [CommRing R]

 theorem block_upper_product_formula {U V : BlockMat m R}
    (hu : ∀ i j, j < i → U i j = 0) (hv : ∀ i j, j < i → V i j = 0)
    {i j : Fin r} (hij : i < j) :
    blockMul U V i j = U i i * V i j + U i j * V j j +
      ∑ k ∈ Ioo i j, U i k * V k j := by
  let f := fun k => U i k * V k j
  have he : (∑ k,f k) = ∑ k ∈ Icc i j,f k := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro k _ hk
    by_cases h : k < i
    · rw [show f k = 0 by change U i k * V k j = 0; rw [hu i k h,Matrix.zero_mul]]
    · have h' : j < k := lt_of_not_ge fun h' => hk (mem_Icc.mpr ⟨le_of_not_gt h,h'⟩)
      rw [show f k = 0 by change U i k * V k j = 0; rw [hv k j h',Matrix.mul_zero]]
  have hi : Icc i j = insert i (insert j (Ioo i j)) := by
    ext k
    simp only [mem_Icc,mem_insert,mem_Ioo]
    omega
  change (∑ k,f k) = f i+f j+∑ k ∈ Ioo i j,f k
  rw [he,hi,sum_insert (by simp [hij.ne]),sum_insert (by simp),add_assoc]

 def unipotentLeftCoordinates (g : blockUnipotent m R) (x : UnipotentCoordinates m R) :
    UnipotentCoordinates m R := unipotentToCoordinates m R (g * unipotentFromCoordinates m R x)

 theorem unipotentLeftCoordinates_apply (g : blockUnipotent m R) (x : UnipotentCoordinates m R)
    (a : UpperPair r) :
    unipotentLeftCoordinates g x a = x a + unipotentToCoordinates m R g a +
      ∑ k ∈ Ioo a.val.1 a.val.2,
        unpackBlock g.val.val a.val.1 k * unipotentBlock m R x k a.val.2 := by
  have he : unpackBlock (g.val * (unipotentFromCoordinates m R x).val).val =
      blockMul (unpackBlock g.val.val) (unipotentBlock m R x) := by
    apply flattenBlock_injective
    exact (flattenBlock_mul (unpackBlock g.val.val) (unipotentBlock m R x)).symm
  change unpackBlock (g.val * (unipotentFromCoordinates m R x).val).val a.val.1 a.val.2 = _
  rw [he,block_upper_product_formula g.property.1 (unipotentBlock_lower m R x) a.property,
    g.property.2,unipotentBlock_diag,Matrix.one_mul,Matrix.mul_one,unipotentBlock_upper m R x _ _ a.property]
  rfl

 theorem unipotentLeftCoordinates_update (g : blockUnipotent m R) (a b : UpperPair r)
    (hba : b≠a) (hle : separation b≤separation a) (x : UnipotentCoordinates m R)
    (y : Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) R) :
    unipotentLeftCoordinates g (update x a y) b = unipotentLeftCoordinates g x b := by
  rw [unipotentLeftCoordinates_apply,unipotentLeftCoordinates_apply,update_of_ne hba]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hbk,hkb⟩ := Finset.mem_Ioo.mp hk
  rw [unipotentBlock_upper m R _ _ _ hkb,unipotentBlock_upper m R _ _ _ hkb]
  rw [update_of_ne]
  intro he
  have h := congrArg separation he
  simp only [separation] at h hle
  omega

 theorem unipotentLeftCoordinates_fibre (g : blockUnipotent m R) (a : UpperPair r)
    (x : UnipotentCoordinates m R) :
    ∃ c : Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) R,
      ∀ y, unipotentLeftCoordinates g (update x a y) a = c+y := by
  refine ⟨unipotentToCoordinates m R g a + ∑ k ∈ Ioo a.val.1 a.val.2,
      unpackBlock g.val.val a.val.1 k * unipotentBlock m R x k a.val.2,?_⟩
  intro y
  rw [unipotentLeftCoordinates_apply,update_self]
  have he : (∑ k ∈ Ioo a.val.1 a.val.2,
      unpackBlock g.val.val a.val.1 k * unipotentBlock m R (update x a y) k a.val.2) =
      ∑ k ∈ Ioo a.val.1 a.val.2,
      unpackBlock g.val.val a.val.1 k * unipotentBlock m R x k a.val.2 := by
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hak,hka⟩ := Finset.mem_Ioo.mp hk
    rw [unipotentBlock_upper m R _ _ _ hka,unipotentBlock_upper m R _ _ _ hka,update_of_ne]
    intro he
    have h := congrArg (fun p : UpperPair r => p.val.1) he
    exact hak.ne h.symm
  rw [he]
  abel

end
end Matrices
