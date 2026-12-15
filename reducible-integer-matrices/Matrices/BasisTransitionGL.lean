module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.Data.Int.Order.Units

@[expose] public section


namespace Matrices
open Matrix Module

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    (b c : Basis ι ℤ M)

/-- Columns of the second integral basis expressed in the first. -/
noncomputable def basisTransitionGL : GL ι ℤ :=
  ⟨b.toMatrix c, c.toMatrix b, b.toMatrix_mul_toMatrix_flip c, c.toMatrix_mul_toMatrix_flip b⟩

@[simp] theorem basisTransitionGL_val : (basisTransitionGL b c).val = b.toMatrix c := rfl

@[simp] theorem basisTransitionGL_apply (i j : ι) :
    basisTransitionGL b c i j = b.repr (c j) i := rfl

@[simp] theorem basisTransitionGL_inv : (basisTransitionGL b c)⁻¹ = basisTransitionGL c b := rfl

theorem basisTransitionGL_column (j : ι) :
    c j = ∑ i, basisTransitionGL b c i j • b i :=
  (b.sum_toMatrix_smul_self c j).symm

theorem basisTransitionGL_inv_column (j : ι) :
    b j = ∑ i, (basisTransitionGL b c)⁻¹ i j • c i :=
  basisTransitionGL_column c b j

theorem basisTransitionGL_det :
    (basisTransitionGL b c).val.det = 1 ∨ (basisTransitionGL b c).val.det = -1 :=
  Int.isUnit_eq_one_or (Matrix.isUnits_det_units _)

theorem basisTransitionGL_abs_det : |(basisTransitionGL b c).val.det| = 1 :=
  Int.isUnit_iff_abs_eq.mp (Matrix.isUnits_det_units _)

theorem basisTransitionGL_mul (d : Basis ι ℤ M) :
    basisTransitionGL b c * basisTransitionGL c d = basisTransitionGL b d :=
  Units.ext (b.toMatrix_mul_toMatrix c d)

end Matrices
