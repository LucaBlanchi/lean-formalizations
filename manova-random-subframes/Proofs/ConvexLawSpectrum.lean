module

public import Proofs.Polar
public import Proofs.Fixed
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

def spec (ha : A.PosSemidef) (f : ℝ → ℝ) :=
  rotateDiag ha.isHermitian.eigenvectorUnitary (fun i => f (ha.isHermitian.eigenvalues i))

def test (ha : A.PosSemidef) (f : ℝ → ℝ) :=
  ∑ i, f (ha.isHermitian.eigenvalues i)

theorem spec_rt (ha : A.PosSemidef) (f : ℝ → ℝ) : rt (spec ha f) = test ha f :=
  rotate_zero _ _ ha.isHermitian.eigenvectorUnitary.2.2

theorem spec_id (ha : A.PosSemidef) : spec ha id = A := ha.isHermitian.spectral_theorem.symm

theorem spec_const (ha : A.PosSemidef) (t : ℝ) : spec ha (fun _ => t) = (t:ℂ) • (1:Mat ι) := by
  let U := (ha.isHermitian.eigenvectorUnitary : Mat ι)
  have he := scalar_rotate U ha.isHermitian.eigenvectorUnitary.2.2
  rw [←he,spec,rotateDiag,rotateDiag,←Matrix.smul_mul,←Matrix.mul_smul,←diagonal_smul]
  simp only [Pi.smul_def,Complex.ofReal_one,smul_eq_mul,mul_one]
  rfl

theorem spec_pos (ha : A.PosSemidef) (hf : ∀ i, 0 ≤ f (ha.isHermitian.eigenvalues i)) :
    PosSemidef (spec ha f) :=
  PosSemidef.mul_mul_conjTranspose_same
    (posSemidef_diagonal_iff.mpr fun i => by exact_mod_cast hf i) _

theorem spec_sub (ha : A.PosSemidef) (f g : ℝ → ℝ) :
    spec ha f - spec ha g = spec ha (fun x => f x-g x) := by
  simp [spec,rotateDiag,←Matrix.sub_mul,←Matrix.mul_sub,diagonal_sub]

theorem spec_smul (ha : A.PosSemidef) (f : ℝ → ℝ) (t : ℝ) :
    (t:ℂ) • spec ha f = spec ha (fun x => t*f x) := by
  rw [spec,spec,rotateDiag,rotateDiag,←Matrix.smul_mul (t:ℂ),←Matrix.mul_smul,←diagonal_smul]
  simp only [Pi.smul_def,smul_eq_mul,Complex.ofReal_mul]

theorem spec_mul (ha : A.PosSemidef) (f g : ℝ → ℝ) :
    spec ha f * spec ha g = spec ha (fun x => f x*g x) :=
  rotate_mul _ ha.isHermitian.eigenvectorUnitary.2.2 ..

theorem spec_resolvent (ha : A.PosSemidef) (hr : 0 ≤ ρ) :
    spec ha (fun x => (1+ρ*x)⁻¹) = (1+(ρ:ℂ) • A)⁻¹ := by
  have he : 1 + (ρ:ℂ) • A = spec ha (fun x => 1+ρ*x) := by
    conv_lhs => rhs; arg 2; rw [←spec_id ha]
    conv_lhs =>
      lhs; rw [←one_smul ℂ (1:Mat ι),←Complex.ofReal_one,←spec_const ha]
    rw [spec_smul]
    simp only [spec,rotateDiag,←Matrix.add_mul,←Matrix.mul_add,diagonal_add,id_eq,Complex.ofReal_add,Complex.ofReal_mul]
  symm
  apply Matrix.inv_eq_right_inv
  rw [he,spec_mul]
  have hh (i : ι) := mul_inv_cancel₀ (show 1+ρ*ha.isHermitian.eigenvalues i ≠ 0 from
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hr (ha.eigenvalues_nonneg i))).ne')
  unfold spec
  simp only [hh]
  exact scalar_rotate _ ha.isHermitian.eigenvectorUnitary.2.2

omit [DecidableEq ι] in
theorem trace_pos_mul (ha : A.PosSemidef) (hb : B.PosSemidef) : 0 ≤ rt (A*B) := by
  classical
  conv_rhs => arg 1; lhs; rw [← spec_id ha]
  rw [spec,rotate_trace]
  exact sum_nonneg fun i _ => mul_nonneg (ha.eigenvalues_nonneg i) (weights_pos _ hb i)

end ConvexLaw

end ManovaMoments
