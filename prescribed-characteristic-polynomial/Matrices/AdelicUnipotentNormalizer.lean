module

public import Matrices.AdelicUnipotentDiagonal
public import Matrices.BlockUnipotentDiagonalMap

@[expose] public section
namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace Matrix MeasureTheory
noncomputable section
variable (K : Type*) [Field K] [NumberField K] {r : ℕ} (m : Fin r → ℕ)
theorem adelicUnipotentDiagonal_inv (d : Prescribed.BlockGL m K)
    (u : blockUnipotent m (AdeleRing (𝓞 K) K)) :
    adelicUnipotentDiagonal K m d⁻¹ (adelicUnipotentDiagonal K m d u) = u := by
  have he : (fun i => principalGLMap (𝓞 K) K (m i) (d⁻¹ i)) =
      (fun i => principalGLMap (𝓞 K) K (m i) (d i))⁻¹ := by
    funext i
    exact map_inv _ _
  unfold adelicUnipotentDiagonal
  rw [he]
  exact unipotentDiagonalConj_inv m _ u

theorem adelicUnipotentDiagonal_principal (d : Prescribed.BlockGL m K)
    (u : (unipotentMap m (algebraMap K (AdeleRing (𝓞 K) K))).range) :
    adelicUnipotentDiagonal K m d u.val ∈
      (unipotentMap m (algebraMap K (AdeleRing (𝓞 K) K))).range := by
  obtain ⟨g,hg⟩ := u.property
  refine ⟨unipotentDiagonalConj m d g,?_⟩
  rw [unipotentDiagonalConj_map,hg]
  rfl

def adelicUnipotentDiagonalEquiv (d : Prescribed.BlockGL m K) :
    blockUnipotent m (AdeleRing (𝓞 K) K) ≃* blockUnipotent m (AdeleRing (𝓞 K) K) where
  toFun := adelicUnipotentDiagonal K m d
  invFun := adelicUnipotentDiagonal K m d⁻¹
  left_inv := adelicUnipotentDiagonal_inv K m d
  right_inv u := by simpa only [inv_inv] using adelicUnipotentDiagonal_inv K m d⁻¹ u
  map_mul' u v := unipotentDiagonalConj_mul m _ u v
end
end Matrices
