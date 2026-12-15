module

public import Matrices.MatrixQRIntegral
public import Matrices.QREquivariance
public import Matrices.QRUniqueness
public import Matrices.ConjugateCount

@[expose] public section


/-! Reduction to upper triangular coordinates on a domain given by the QR factor. -/
namespace Matrices
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {n : ℕ} {K : Type*}

def qrUpper (A : Matrix (Fin n) (Fin n) ℝ) :=
  qrR (fun j => WithLp.toLp 2 (A.col j))

theorem measurable_qrUpper : Measurable (qrUpper (n := n)) := by
  refine measurable_qrR.comp (Measurable.of_eval fun j => ?_)
  exact ((PiLp.volume_preserving_toLp (Fin n)).measurable).comp
    (Measurable.of_eval fun i => (measurable_pi_apply j).comp (measurable_pi_apply i))

theorem qrUpper_left_orthogonal (A : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) :
    qrUpper (U * A) = qrUpper A := qrR_left_orthogonal A hU

theorem qrUpper_eq {A : Matrix (Fin n) (Fin n) ℝ}
    (hu : A.IsUpperTriangular) (hp : ∀ i, 0 < A i i) : qrUpper A = A := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  apply qrR_eq_of_upper b.orthonormal hu hp
  intro j
  exact (b.sum_repr (WithLp.toLp 2 (A.col j))).symm

theorem qrUpper_triangular (t : Fin n → ℝ) (u : UpperPair n → ℝ) :
    qrUpper (diagonal (Real.exp ∘ t) * unitUpper u) = diagonal (Real.exp ∘ t) * unitUpper u := by
  apply qrUpper_eq
  · intro i j h
    change j < i at h
    simp [diagonal_mul, unitUpper, qrEntry, not_lt.mpr h.le, h.ne']
  · intro i
    simp [diagonal_mul, unitUpper, qrEntry, Real.exp_pos]

variable (S : Set (Matrix (Fin n) (Fin n) ℝ)) (M : K → Matrix (Fin n) (Fin n) ℝ) (L : ℝ)

def qrDomainCount (A : Matrix (Fin n) (Fin n) ℝ) : ℝ≥0∞ :=
  S.indicator (fun _ => 1) (qrUpper A) * conjugateCount M L A

theorem measurable_qrDomainCount [Countable K] (hS : MeasurableSet S) :
    Measurable (qrDomainCount S M L) :=
  ((measurable_const.indicator hS).comp measurable_qrUpper).mul (measurable_conjugateCount M L)

theorem qrDomainCount_left_orthogonal (A : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) :
    qrDomainCount S M L (U * A) = qrDomainCount S M L A := by
  simp only [qrDomainCount, qrUpper_left_orthogonal A hU, conjugateCount_left_orthogonal M L A hU]

theorem qrDomainCount_integral [Countable K] (hS : MeasurableSet S) :
    (∫⁻ A, qrDomainCount S M L A ∂matrixVolume (Fin n) (Fin n)) = qrSphereMass n *
      ∫⁻ t : Fin n → ℝ, ENNReal.ofReal ((∏ i, Real.exp (t i)) ^ n *
        ∏ i, ∏ j with i < j, Real.exp (t i) / Real.exp (t j)) *
      ∫⁻ u : UpperPair n → ℝ, S.indicator (fun _ => (1 : ℝ≥0∞))
        (diagonal (Real.exp ∘ t) * unitUpper u) *
        conjugateCount M L (diagonal (Real.exp ∘ t) * unitUpper u) := by
  rw [matrix_qr_integral (measurable_qrDomainCount S M L hS)
    (fun _ hU A => qrDomainCount_left_orthogonal S M L A ((mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU))]
  simp only [qrDomainCount, qrUpper_triangular]

end
end Matrices
