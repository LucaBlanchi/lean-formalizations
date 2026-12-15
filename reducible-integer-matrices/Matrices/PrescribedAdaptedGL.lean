module

public import Matrices.PrescribedMovement
public import Matrices.PrescribedBlockSplit
public import Matrices.PrescribedActualProjection

@[expose] public section

namespace Matrices.Prescribed
open Matrix Module Submodule
noncomputable section
set_option maxHeartbeats 1300000
variable {r n : ℕ} (m : Fin r → ℕ)

def blockEquiv (h : ∑ i,m i = n) := (orderedBlockIndex m).trans (finCongr h)

def reorderMat (h : ∑ i,m i = n) (A : Mat n) : BMat m :=
  A.submatrix (blockEquiv m h) (blockEquiv m h)

theorem reorderMat_injective (h : ∑ i,m i = n) : Function.Injective (reorderMat m h) := by
  intro A B he
  ext i j
  obtain ⟨i,rfl⟩ := (blockEquiv m h).surjective i
  obtain ⟨j,rfl⟩ := (blockEquiv m h).surjective j
  exact congrArg (fun M => M i j) he

def adaptedGL (h : ∑ i,m i = n)
    (b : (BlockIndex m → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) : GL (BlockIndex m) ℚ :=
  let e := b.trans (LinearEquiv.funCongrLeft ℚ ℚ (blockEquiv m h))
  ⟨LinearMap.toMatrix' e.toLinearMap,LinearMap.toMatrix' e.symm.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp]; simp,
    by rw [← LinearMap.toMatrix'_comp]; simp⟩

theorem adaptedGL_apply (h : ∑ i,m i = n)
    (b : (BlockIndex m → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) (x : BlockIndex m → ℚ) (i : BlockIndex m) :
    ((adaptedGL m h b).val *ᵥ x) i = b x (blockEquiv m h i) := by
  unfold adaptedGL
  simp only [LinearMap.toMatrix'_mulVec]
  rfl

theorem adaptedGL_rotate (h : ∑ i,m i = n)
    (b : (BlockIndex m → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) (A : Mat n) (M : BMat m)
    (he : ∀ x,b (M *ᵥ x) = A *ᵥ b x) :
    rotate m (reorderMat m h A) (adaptedGL m h b) = M := by
  let η := adaptedGL m h b
  have hh : reorderMat m h A * η.val = η.val * M := by
    apply Matrix.mulVec_injective
    funext x i
    rw [← mulVec_mulVec,← mulVec_mulVec,adaptedGL_apply,he]
    rw [Matrix.mulVec,dotProduct,Matrix.mulVec,dotProduct,
      ← (blockEquiv m h).sum_comp (fun j => A (blockEquiv m h i) j * b x j)]
    exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (adaptedGL_apply m h b x j)
  change η.inv * reorderMat m h A * η.val = _
  rw [Matrix.mul_assoc,hh,← Matrix.mul_assoc,η.inv_val,one_mul]

end
end Matrices.Prescribed
