module

public import Proofs.ConvexLawSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace ConvexLaw
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B Z H : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

theorem rt_bound (A : Mat ι) : |rt A| ≤ Fintype.card ι * ‖A‖ := by
  rw [rt,trace,Complex.re_sum]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (s:=univ) (fun i _ =>
    (Complex.abs_re_le_norm (A i i)).trans (entry A i i))).trans (by simp))

theorem rows_norm [Nonempty κ] (X : Matrix κ ι ℂ) (hx : X*Xᴴ = 1) :
    ‖X‖ = 1 := by
  have he := l2_opNorm_conjTranspose_mul_self Xᴴ
  rw [conjTranspose_conjTranspose,hx,norm_one,l2_opNorm_conjTranspose] at he
  nlinarith [norm_nonneg X]

variable [Nonempty ι]

theorem eigen_norm (ha : A.PosSemidef) (i : ι) :
    ha.isHermitian.eigenvalues i ≤ ‖A‖ := by
  let V := (ha.isHermitian.eigenvectorUnitary : Mat ι)
  have hu : Vᴴ*V = 1 := ha.isHermitian.eigenvectorUnitary.2.1
  have hv : V*Vᴴ = 1 := ha.isHermitian.eigenvectorUnitary.2.2
  have hn := rows_norm _ hv
  have he : Vᴴ*A*V = diagonal (fun i => (ha.isHermitian.eigenvalues i : ℂ)) := by
    conv_lhs => lhs; rhs; rw [←spec_id ha]
    rw [spec,rotateDiag]
    change Vᴴ*(V*_ *Vᴴ)*V = _
    rw [Matrix.mul_assoc,Matrix.mul_assoc _ Vᴴ,hu,Matrix.mul_one,←Matrix.mul_assoc,hu,Matrix.one_mul]
    rfl
  have hb := (entry (Vᴴ*A*V) i i).trans ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _)))
  simpa [he,l2_opNorm_conjTranspose,hn,abs_of_nonneg (ha.eigenvalues_nonneg i)] using hb

theorem spec_norm (ha : A.PosSemidef) (hm : 0 ≤ M)
    (hf : ∀ i, |f (ha.isHermitian.eigenvalues i)| ≤ M) :
    ‖spec ha f‖ ≤ M := by
  let V := (ha.isHermitian.eigenvectorUnitary : Mat ι)
  have hn : ‖V‖=1 := rows_norm _ ha.isHermitian.eigenvectorUnitary.2.2
  rw [spec,rotateDiag]
  refine (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _)).trans ?_)
  rw [l2_opNorm_diagonal,l2_opNorm_conjTranspose,hn,one_mul,mul_one,
    pi_norm_le_iff_of_nonneg hm]
  simpa using hf

def kernel (ρ : ℝ) (x : ℝ) := (1+ρ*x)⁻¹
def R (A : Mat ι) (ρ : ℝ) := (1+(ρ:ℂ) • A)⁻¹

theorem contraction (ha : A.PosSemidef) (hr : 0 ≤ ρ) : ‖R A ρ‖ ≤ 1 := by
  rw [R,←spec_resolvent ha hr]
  refine spec_norm ha zero_le_one fun i => ?_
  have hi := mul_nonneg hr (ha.eigenvalues_nonneg i)
  rw [abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith)

end ConvexLaw

end ManovaMoments
