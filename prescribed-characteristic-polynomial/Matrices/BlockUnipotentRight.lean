module

public import Matrices.BlockUnipotentProduct

@[expose] public section
namespace Matrices
open Matrix Finset Function
open scoped Classical
noncomputable section
variable {r : ℕ} {m : Fin r → ℕ} {R : Type*} [CommRing R]
 def unipotentRightCoordinates (g : blockUnipotent m R) (x : UnipotentCoordinates m R) :
    UnipotentCoordinates m R := unipotentToCoordinates m R (unipotentFromCoordinates m R x * g)

 theorem unipotentRightCoordinates_apply (g : blockUnipotent m R) (x : UnipotentCoordinates m R)
    (a : UpperPair r) :
    unipotentRightCoordinates g x a = x a + unipotentToCoordinates m R g a +
      ∑ k ∈ Ioo a.val.1 a.val.2,
        unipotentBlock m R x a.val.1 k * unpackBlock g.val.val k a.val.2 := by
  have he : unpackBlock ((unipotentFromCoordinates m R x).val * g.val).val =
      blockMul (unipotentBlock m R x) (unpackBlock g.val.val) := by
    apply flattenBlock_injective
    exact (flattenBlock_mul (unipotentBlock m R x) (unpackBlock g.val.val)).symm
  change unpackBlock ((unipotentFromCoordinates m R x).val * g.val).val a.val.1 a.val.2 = _
  rw [he,block_upper_product_formula (unipotentBlock_lower m R x) g.property.1 a.property,
    unipotentBlock_diag,g.property.2,Matrix.one_mul,Matrix.mul_one,unipotentBlock_upper m R x _ _ a.property]
  congr 1
  exact add_comm _ _

 theorem unipotentRightCoordinates_update (g : blockUnipotent m R) (a b : UpperPair r)
    (hba : b≠a) (hle : separation b≤separation a) (x : UnipotentCoordinates m R)
    (y : Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) R) :
    unipotentRightCoordinates g (update x a y) b = unipotentRightCoordinates g x b := by
  rw [unipotentRightCoordinates_apply,unipotentRightCoordinates_apply,update_of_ne hba]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hbk,hkb⟩ := Finset.mem_Ioo.mp hk
  rw [unipotentBlock_upper m R _ _ _ hbk,unipotentBlock_upper m R _ _ _ hbk]
  rw [update_of_ne]
  intro he
  have h := congrArg separation he
  simp only [separation] at h hle
  omega

 theorem unipotentRightCoordinates_fibre (g : blockUnipotent m R) (a : UpperPair r)
    (x : UnipotentCoordinates m R) :
    ∃ c : Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) R,
      ∀ y, unipotentRightCoordinates g (update x a y) a = c+y := by
  refine ⟨unipotentToCoordinates m R g a + ∑ k ∈ Ioo a.val.1 a.val.2,
      unipotentBlock m R x a.val.1 k * unpackBlock g.val.val k a.val.2,?_⟩
  intro y
  rw [unipotentRightCoordinates_apply,update_self]
  have he : (∑ k ∈ Ioo a.val.1 a.val.2,
      unipotentBlock m R (update x a y) a.val.1 k * unpackBlock g.val.val k a.val.2) =
      ∑ k ∈ Ioo a.val.1 a.val.2,
      unipotentBlock m R x a.val.1 k * unpackBlock g.val.val k a.val.2 := by
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hak,hka⟩ := Finset.mem_Ioo.mp hk
    rw [unipotentBlock_upper m R _ _ _ hak,unipotentBlock_upper m R _ _ _ hak,update_of_ne]
    intro he
    have h := congrArg (fun p : UpperPair r => p.val.2) he
    exact hka.ne h
  rw [he]
  abel

end
end Matrices
