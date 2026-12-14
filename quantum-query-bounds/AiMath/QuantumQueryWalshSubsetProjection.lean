module

public import AiMath.QuantumConvolutionBasics
public import AiMath.QuantumQueryParityGeometry

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

noncomputable def walshSubsetDiagonal {n : ℕ} (A : Finset (Finset (Fin n))) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  Matrix.diagonal (fun S => if S ∈ A then 1 else 0)

/-- The orthogonal projection onto any explicitly selected Walsh frequencies,
with the computational input labels used in the paper. -/
noncomputable def walshSubsetProjection {n : ℕ} (A : Finset (Finset (Fin n))) :
    Matrix (Cube n) (Cube n) ℝ :=
  (walshMatrix n*walshSubsetDiagonal A*(walshMatrix n).transpose).submatrix
    (cubeSubsetEquiv n) (cubeSubsetEquiv n)

 theorem walshSubsetDiagonal_idempotent {n : ℕ} (A : Finset (Finset (Fin n))) :
    walshSubsetDiagonal A*walshSubsetDiagonal A=walshSubsetDiagonal A := by
  simp only [walshSubsetDiagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext S
  split_ifs <;> norm_num

 theorem walshSubsetProjection_symmetric {n : ℕ} (A : Finset (Finset (Fin n))) :
    (walshSubsetProjection A).transpose=walshSubsetProjection A := by
  simp [walshSubsetProjection,walshSubsetDiagonal,Matrix.transpose_mul,Matrix.mul_assoc]

 theorem walshSubsetProjection_idempotent {n : ℕ} (A : Finset (Finset (Fin n))) :
    walshSubsetProjection A*walshSubsetProjection A=walshSubsetProjection A := by
  let H := walshMatrix n
  let D := walshSubsetDiagonal A
  have hm : (H*D*H.transpose)*(H*D*H.transpose)=H*D*H.transpose := by
    calc
      _ = H*D*(H.transpose*H)*D*H.transpose := by noncomm_ring
      _ = H*(D*D)*H.transpose := by
        rw [walshMatrix_orthogonal,Matrix.mul_one]
        noncomm_ring
      _ = _ := by rw [walshSubsetDiagonal_idempotent]
  unfold walshSubsetProjection
  rw [Matrix.submatrix_mul_equiv,hm]

 theorem walshSubsetProjection_full (n : ℕ) :
    walshSubsetProjection (Finset.univ : Finset (Finset (Fin n)))=1 := by
  have hd : walshSubsetDiagonal (Finset.univ : Finset (Finset (Fin n)))=1 := by
    simp [walshSubsetDiagonal]
  rw [walshSubsetProjection,hd,Matrix.mul_one,walshMatrix_orthogonal_rows]
  exact Matrix.submatrix_one_equiv _

 theorem walshSubsetProjection_kernel {n : ℕ} (A : Finset (Finset (Fin n))) (x y : Cube n) :
    walshSubsetProjection A x y=((2:ℝ)^n)⁻¹*∑ S ∈ A,walsh S x*walsh S y := by
  have hscale : ((Real.sqrt ((2:ℝ)^n))⁻¹)^2=((2:ℝ)^n)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt (by positivity)]
  change ((walshMatrix n*walshSubsetDiagonal A)*(walshMatrix n).transpose)
    (cubeSubsetEquiv n x) (cubeSubsetEquiv n y)=_
  rw [Matrix.mul_apply]
  simp only [walshSubsetDiagonal,Matrix.mul_diagonal,Matrix.transpose_apply,walshMatrix,
    Equiv.symm_apply_apply]
  calc
    _ = ((2:ℝ)^n)⁻¹*∑ S : Finset (Fin n),if S ∈ A then walsh S x*walsh S y else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hs : S ∈ A <;> simp only [hs,ite_true,ite_false,mul_one,mul_zero,zero_mul]
      rw [← hscale]
      ring
    _ = _ := by rw [← Finset.sum_filter]; simp

 theorem walshSubsetProjection_cutoff (n q : ℕ) :
    walshSubsetProjection (cutoff n q)=cutoffMatrix n q := by
  ext x y
  rw [walshSubsetProjection_kernel]
  rfl

/-- Finite inclusion-exclusion holds entrywise for actual Fourier projections. -/
theorem walshSubsetProjection_union_inter {n : ℕ} (A C : Finset (Finset (Fin n))) :
    walshSubsetProjection (A ∪ C)+walshSubsetProjection (A ∩ C)=
      walshSubsetProjection A+walshSubsetProjection C := by
  ext x y
  simp only [Matrix.add_apply,walshSubsetProjection_kernel,← mul_add]
  congr 1
  exact Finset.sum_union_inter

#print axioms walshSubsetProjection_idempotent
#print axioms walshSubsetProjection_kernel
end AiMath.Quantum
