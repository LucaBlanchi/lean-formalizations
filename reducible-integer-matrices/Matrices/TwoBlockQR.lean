module

public import Matrices.QRDomain
public import Matrices.TwoBlockTriangular

@[expose] public section


namespace Matrices
open Matrix

theorem qrUpper_twoBlock {k l : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin k) (Fin l) ℝ) (S : Matrix (Fin l) (Fin l) ℝ)
    (hR : R.IsUpperTriangular) (hS : S.IsUpperTriangular)
    (hp : ∀ i, 0 < R i i) (hq : ∀ i, 0 < S i i) :
    qrUpper (twoBlockFin R X S) = twoBlockFin R X S :=
  qrUpper_eq (twoBlockFin_upper R X S hR hS) (twoBlockFin_diag_pos R X S hp hq)

theorem qrUpper_orthogonal_twoBlock {k l : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin k) (Fin l) ℝ) (S : Matrix (Fin l) (Fin l) ℝ)
    {Q : Matrix (Fin (k+l)) (Fin (k+l)) ℝ} (hQ : Qᵀ*Q=1)
    (hR : R.IsUpperTriangular) (hS : S.IsUpperTriangular)
    (hp : ∀ i, 0 < R i i) (hq : ∀ i, 0 < S i i) :
    qrUpper (Q * twoBlockFin R X S) = twoBlockFin R X S := by
  rw [qrUpper_left_orthogonal _ hQ, qrUpper_twoBlock R X S hR hS hp hq]
end Matrices
