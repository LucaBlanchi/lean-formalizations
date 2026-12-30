module

public import Proofs.Numerals
public import Proofs.ConvexLawMean
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Operator
open Filter Topology
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {A B D W : Matrix ι ι ℝ} {x y : ι → ℝ} {t s a d : ℝ} {f : ℝ → ℝ}

attribute [local instance] twoAtLeastTwo in
/-- Midpoint operator convexity on positive semidefinite real symmetric matrices.
Continuity is imposed separately. -/
def Midpoint (f : ℝ → ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (A B : Matrix I I ℝ), PosSemidef A → PosSemidef B →
    PosSemidef (cfc f A + cfc f B - (2:ℝ) • cfc f ((2:ℝ)⁻¹ • (A+B)))

theorem diag_pass {V : Matrix ι J ℝ}
    {z : J → ℝ} (h : diagonal x * V = V * diagonal z) (f : ℝ → ℝ) :
    diagonal (f ∘ x) * V = V * diagonal (f ∘ z) := by
  ext i j
  have he := congrArg (fun M => M i j) h
  simp only [diagonal_mul,mul_diagonal,Function.comp_apply] at he ⊢
  by_cases hv : V i j = 0
  · simp [hv]
  rw [mul_comm (V i j)] at he
  rw [mul_right_cancel₀ hv he,mul_comm]

theorem matrix_pass (hA : A.IsHermitian) {V : Matrix ι J ℝ}
    {z : J → ℝ} (h : A * V = V * diagonal z) (f : ℝ → ℝ) :
    cfc f A * V = V * diagonal (f ∘ z) := by
  let U := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  have hl : Uᴴ*U = 1 := hA.eigenvectorUnitary.2.1
  have hr : U*Uᴴ = 1 := hA.eigenvectorUnitary.2.2
  have hh : A = U * diagonal hA.eigenvalues * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply,U,Function.comp_def,Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have he : cfc f A = U * diagonal (f ∘ hA.eigenvalues) * Uᴴ := by
    rw [hA.cfc_eq,IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    simp [U,Function.comp_def,Matrix.star_eq_conjTranspose]
  have hw : diagonal hA.eigenvalues * (Uᴴ*V) = (Uᴴ*V)*diagonal z := by
    rw [Matrix.mul_assoc,←h]
    conv_rhs => rw [hh]
    conv_rhs => rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←Matrix.mul_assoc,hl,
      Matrix.one_mul,Matrix.mul_assoc]
  rw [he,Matrix.mul_assoc,Matrix.mul_assoc,diag_pass hw,←Matrix.mul_assoc,←Matrix.mul_assoc,hr,
    Matrix.one_mul]

theorem diag_calc (x : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal x) = diagonal (f ∘ x) := by
  simpa using matrix_pass (A:=diagonal x) (by simp [Matrix.IsHermitian])
    (V:=(1:Matrix ι ι ℝ)) (z:=x) (by simp) f

end Operator

end ManovaMoments
