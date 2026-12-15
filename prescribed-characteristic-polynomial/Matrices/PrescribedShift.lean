module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.Abel

@[expose] public section

namespace Matrices.Prescribed

open Matrix

variable {E : Type*} [Field E] {n : ℕ} (a b : Fin (n+1) → ℕ)

/-- At distance h−1, a and b are the two windows of column lengths
beginning h−1 layers apart. Translation changes the distance-h offsets
by this commutator with the adjacent blocks. -/
def offsetShift
    (p : ∀ i : Fin n, Matrix (Fin (a i.castSucc)) (Fin (a i.succ)) E)
    (q : ∀ i : Fin n, Matrix (Fin (b i.castSucc)) (Fin (b i.succ)) E) :
    (∀ i, Matrix (Fin (a i)) (Fin (b i)) E) →ₗ[E]
      (∀ i : Fin n, Matrix (Fin (a i.castSucc)) (Fin (b i.succ)) E) where
  toFun v i := v i.castSucc * q i - p i * v i.succ
  map_add' v w := by ext1; simp only [Pi.add_apply,Matrix.add_mul,Matrix.mul_add];abel
  map_smul' c v := by ext1; simp [Matrix.smul_mul,Matrix.mul_smul,smul_sub]

theorem offsetShift_surjective
    (p : ∀ i : Fin n, Matrix (Fin (a i.castSucc)) (Fin (a i.succ)) E)
    (q : ∀ i : Fin n, Matrix (Fin (b i.castSucc)) (Fin (b i.succ)) E)
    (hq : ∀ i,Function.Injective (q i).mulVec) :
    Function.Surjective (offsetShift a b p q) := by
  have he (i : Fin n) : ∃ t : Matrix (Fin (b i.succ)) (Fin (b i.castSucc)) E,
      t * q i = 1 := by
    obtain ⟨g,hg⟩ := (q i).toLin'.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (hq i))
    refine ⟨LinearMap.toMatrix' g,Matrix.toLin'.injective ?_⟩
    rw [Matrix.toLin'_mul,Matrix.toLin'_one,Matrix.toLin'_toMatrix',hg]
  choose t ht using he
  intro X
  let v (i : Fin (n+1)) : Matrix (Fin (a i)) (Fin (b i)) E :=
    Fin.reverseInduction (motive := fun j => Matrix (Fin (a j)) (Fin (b j)) E)
      0 (fun j w => (X j + p j * w) * t j) i
  refine ⟨v,funext fun i => ?_⟩
  change v i.castSucc * q i - p i * v i.succ = X i
  unfold v
  rw [Fin.reverseInduction_castSucc,Matrix.mul_assoc,ht,Matrix.mul_one,add_sub_cancel_right]

end Matrices.Prescribed
