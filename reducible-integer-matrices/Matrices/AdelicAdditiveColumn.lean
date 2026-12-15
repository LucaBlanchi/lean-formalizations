module

public import Matrices.AdelicAdditiveLocal
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

namespace Matrices
open Matrix
noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

def additiveColumn (a b : Fin n) (x : Fin n → R) (c u : R) : Matrix (Fin n) (Fin n) R :=
  transvection a b (-c) * (1 : Matrix (Fin n) (Fin n) R).updateCol a (transvection a b c *ᵥ x) *
    diagonal (fun i => if i = b then u else 1)

theorem additiveColumn_det {a b : Fin n} (hab : a ≠ b) (x : Fin n → R) (c u : R)
    (hu : (x a + c * x b) * u = 1) : (additiveColumn a b x c u).det = 1 := by
  rw [additiveColumn,det_mul,det_mul,det_transvection_of_ne a b hab,one_mul,
    ← cramer_apply,cramer_one,det_diagonal]
  simp [mulVec, dotProduct, transvection,Matrix.one_apply,single_apply,add_mul,Finset.sum_add_distrib,hu]

theorem additiveColumn_first {a b : Fin n} (hab : a ≠ b) (x : Fin n → R) (c u : R) (i : Fin n) :
    additiveColumn a b x c u i a = x i := by
  rw [additiveColumn,mul_diagonal,ite_eq_right hab,mul_one]
  change ((transvection a b (-c) * _).col a) i = _
  change (transvection a b (-c) *ᵥ ((1 : Matrix (Fin n) (Fin n) R).updateCol a (transvection a b c *ᵥ x)).col a) i = x i
  have h (z : Fin n → R) : ((1 : Matrix (Fin n) (Fin n) R).updateCol a z).col a = z := by
    funext j
    exact updateCol_self
  rw [h,mulVec_mulVec,transvection_mul_transvection_same a b hab,neg_add_cancel,transvection_zero,
    one_mulVec]

end
end Matrices
