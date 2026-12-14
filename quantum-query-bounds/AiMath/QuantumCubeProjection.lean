module

public import AiMath.QuantumCubeBasis
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

/-- The actual set of Fourier indices allowed by the query budget. -/
def cutoff (n q : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => S.card ≤ q)

/-- Counting-measure kernel of the low-degree orthogonal projection. -/
noncomputable def cutoffKernel (n q : ℕ) (x y : Cube n) : ℝ :=
  ((2 : ℝ)^n)⁻¹ * ∑ S ∈ cutoff n q, walsh S x * walsh S y

/-- Every diagonal entry is the retained fraction of Fourier characters. -/
theorem cutoffKernel_diagonal (n q : ℕ) (x : Cube n) :
    cutoffKernel n q x x = (cutoff n q).card / (2 : ℝ)^n := by
  simp [cutoffKernel,div_eq_mul_inv,mul_comm]

 theorem cutoffKernel_symmetric (n q : ℕ) (x y : Cube n) :
    cutoffKernel n q x y = cutoffKernel n q y x := by
  simp only [cutoffKernel,mul_comm]

/-- The Fourier cutoff as an explicitly defined linear map. -/
noncomputable def cutoffProjection (n q : ℕ) :
    (Cube n → ℝ) →ₗ[ℝ] (Cube n → ℝ) :=
  ∑ S ∈ cutoff n q, (fourierLinear S).smulRight (walsh S)

 theorem cutoffProjection_apply (n q : ℕ) (f : Cube n → ℝ) (x : Cube n) :
    cutoffProjection n q f x = ∑ S ∈ cutoff n q, fourier f S * walsh S x := by
  simp [cutoffProjection,fourierLinear]

 theorem fourier_cutoffProjection (n q : ℕ) (f : Cube n → ℝ) (T : Finset (Fin n)) :
    fourier (cutoffProjection n q f) T = if T ∈ cutoff n q then fourier f T else 0 := by
  change fourierLinear T (cutoffProjection n q f) = _
  simp [cutoffProjection,map_sum,map_smul,fourierLinear,fourier_walsh]

/-- The explicitly constructed Fourier cutoff is idempotent. -/
theorem cutoffProjection_idempotent (n q : ℕ) (f : Cube n → ℝ) :
    cutoffProjection n q (cutoffProjection n q f) = cutoffProjection n q f := by
  ext x
  simp only [cutoffProjection_apply,fourier_cutoffProjection]
  apply Finset.sum_congr rfl
  intro S hS
  simp [hS]

/-- Applying the projection agrees with multiplying by the stated kernel. -/
theorem cutoffProjection_kernel (n q : ℕ) (f : Cube n → ℝ) (x : Cube n) :
    cutoffProjection n q f x = ∑ y, cutoffKernel n q x y * f y := by
  simp only [cutoffProjection_apply,fourier,cutoffKernel,zpow_neg,zpow_natCast,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  ring

/-- The kernel sends a coordinate basis vector to its corresponding column. -/
theorem cutoffProjection_delta (n q : ℕ) (y x : Cube n) :
    cutoffProjection n q (fun z => if z=y then 1 else 0) x = cutoffKernel n q x y := by
  rw [cutoffProjection_kernel]
  simp

noncomputable def cutoffMatrix (n q : ℕ) : Matrix (Cube n) (Cube n) ℝ :=
  cutoffKernel n q

 theorem cutoffKernel_isSymm (n q : ℕ) :
    (cutoffMatrix n q).IsSymm := by
  ext x y
  exact cutoffKernel_symmetric n q y x

/-- The same idempotence in the matrix API used by the measurement estimates. -/
theorem cutoffKernel_idempotent (n q : ℕ) :
    cutoffMatrix n q * cutoffMatrix n q = cutoffMatrix n q := by
  ext x y
  have hh := congrFun (cutoffProjection_idempotent n q (fun z => if z=y then 1 else 0)) x
  have hi : cutoffProjection n q (fun z => if z=y then 1 else 0) =
      fun z => cutoffKernel n q z y := by ext z; exact cutoffProjection_delta n q y z
  rw [hi,cutoffProjection_kernel] at hh
  exact hh

 theorem cutoffProjection_character (n q : ℕ) (S : Finset (Fin n)) (hS : S ∈ cutoff n q) :
    cutoffProjection n q (walsh S) = walsh S := by
  ext x
  simp [cutoffProjection_apply,fourier_walsh,hS]

#print axioms cutoffProjection_idempotent
#print axioms cutoffProjection_kernel
end AiMath.Quantum
