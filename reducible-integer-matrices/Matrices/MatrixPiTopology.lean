module

public import Matrices.MatrixProductTopology

@[expose] public section

namespace Matrices
open Matrix
noncomputable section

variable {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)]
    [∀ i, TopologicalSpace (R i)] (n : ℕ)

def matrixPiRingEquiv : Matrix (Fin n) (Fin n) (∀ i, R i) ≃+*
    ∀ i, Matrix (Fin n) (Fin n) (R i) where
  toFun M i j k := M j k i
  invFun M j k i := M i j k
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' M N := by
    ext i j k
    change (∑ x, M j x * N x k) i = ∑ x, M j x i * N x k i
    simp only [Finset.sum_apply,Pi.mul_apply]
  map_add' _ _ := rfl

def matrixPiContinuousEquiv : Matrix (Fin n) (Fin n) (∀ i, R i) ≃ₜ*
    ∀ i, Matrix (Fin n) (Fin n) (R i) where
  __ := (matrixPiRingEquiv R n).toMulEquiv
  continuous_toFun := continuous_pi fun i => continuous_pi fun j => continuous_pi fun k =>
    (continuous_apply i).comp (continuous_apply_apply j k)
  continuous_invFun := continuous_pi fun j => continuous_pi fun k => continuous_pi fun i =>
    (continuous_apply_apply j k).comp (continuous_apply i)

def matrixMapContinuousEquiv {A B : Type*} [CommRing A] [CommRing B]
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃+* B)
    (he : Continuous e) (hi : Continuous e.symm) (n : ℕ) :
    Matrix (Fin n) (Fin n) A ≃ₜ* Matrix (Fin n) (Fin n) B where
  __ := e.mapMatrix.toMulEquiv
  continuous_toFun := continuous_pi fun i => continuous_pi fun j =>
    he.comp (continuous_apply_apply i j)
  continuous_invFun := continuous_pi fun i => continuous_pi fun j =>
    hi.comp (continuous_apply_apply i j)

def continuousMulEquivProd {A B C D : Type*} [Monoid A] [Monoid B] [Monoid C] [Monoid D]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    (e : A ≃ₜ* B) (f : C ≃ₜ* D) : A × C ≃ₜ* B × D where
  __ := e.toMulEquiv.prodCongr f.toMulEquiv
  continuous_toFun := by
    change Continuous (fun x : A × C => (e x.1,f x.2))
    exact e.continuous.prodMap f.continuous
  continuous_invFun := by
    change Continuous (fun x : B × D => (e.symm x.1,f.symm x.2))
    exact e.symm.continuous.prodMap f.symm.continuous

end
end Matrices
