module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-! Actual finite sums-of-squares cone, without a closedness assumption. -/
namespace AiMath.Quantum
open scoped BigOperators
open Matrix
variable {ι : Type*} [Fintype ι]

/-- A finite sum of squares of real amplitudes in V. -/
def isSOS (V : Submodule ℝ (ι → ℝ)) (p : ι → ℝ) : Prop :=
  ∃ (m : ℕ) (v : Fin m → (ι → ℝ)), (∀ j, v j ∈ V) ∧
    ∀ i, p i = ∑ j, (v j i)^2

/-- Testing the actual SOS cone is equivalent to testing its individual squares. -/
theorem dual_sos_iff_squares (V : Submodule ℝ (ι → ℝ)) (l : ι → ℝ) :
    (∀ p, isSOS V p → 0 ≤ ∑ i, l i * p i) ↔
    (∀ v ∈ V, 0 ≤ ∑ i, l i * (v i)^2) := by
  constructor
  · intro h v hv
    apply h (fun i => (v i)^2)
    refine ⟨1, fun _ => v, fun _ => hv, ?_⟩
    simp
  · intro h p ⟨m,v,hv,hp⟩
    simp_rw [hp, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg (fun j _ => h (v j) (hv j))

/-- Cone elements are pointwise nonnegative, with no bound on the number of squares. -/
theorem isSOS_nonneg (V : Submodule ℝ (ι → ℝ)) (p : ι → ℝ)
    (hp : isSOS V p) (i : ι) : 0 ≤ p i := by
  obtain ⟨m,v,_,h⟩ := hp
  rw [h i]
  exact Finset.sum_nonneg (fun j _ => sq_nonneg (v j i))

/-- Real and imaginary amplitudes can be separated without changing the cone. -/
theorem complex_square_decomposition (a b : ℝ) :
    Complex.normSq (a + b*Complex.I) = a^2+b^2 := by
  simp [Complex.normSq_apply, pow_two]

/-- The matrix dual characterization for the range of an arbitrary real matrix.
For the Fourier projection P this is precisely the PSD test in §3. -/
theorem dual_sos_range_iff_posSemidef [DecidableEq ι]
    (P : Matrix ι ι ℝ) (l : ι → ℝ) :
    (∀ p, isSOS (LinearMap.range P.mulVecLin) p → 0 ≤ ∑ i, l i*p i) ↔
    (P.transpose * Matrix.diagonal l * P).PosSemidef := by
  have hd : (Matrix.diagonal l).IsHermitian := by
    simp [Matrix.IsHermitian]
  have hm : (P.transpose * Matrix.diagonal l * P).IsHermitian := by
    simpa using Matrix.isHermitian_conjTranspose_mul_mul P hd
  have hform (x : ι → ℝ) :
      star x ⬝ᵥ ((P.transpose * Matrix.diagonal l * P) *ᵥ x) =
        ∑ i, l i*((P *ᵥ x) i)^2 := by
    simp only [star_trivial]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [Matrix.mulVec_diagonal, dotProduct, Pi.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [dual_sos_iff_squares, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨hm, fun x => ?_⟩
    rw [hform]
    exact h (P *ᵥ x) ⟨x,rfl⟩
  · intro h v hv
    obtain ⟨x,rfl⟩ := hv
    simpa only [← hform, Matrix.mulVecLin_apply] using h.2 x

#print axioms dual_sos_iff_squares
#print axioms isSOS_nonneg
#print axioms dual_sos_range_iff_posSemidef
end AiMath.Quantum
