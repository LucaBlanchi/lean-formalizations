module

public import Proofs.SamplingHinge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Sampling
open Filter Topology ConvexLaw Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m : Option ℕ} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}
variable {X Y : Bits ι → ℝ}

variable {A H : Mat ι} {δ : ℝ} [Nonempty ι]

theorem trace_bound (hh : H.PosSemidef) (ha : ‖A‖ ≤ δ) : |rt (H*A)| ≤ δ*rt H := by
  let V := (hh.isHermitian.eigenvectorUnitary : Mat ι)
  have hv : V*Vᴴ=1 := hh.isHermitian.eigenvectorUnitary.2.2
  have hn := rows_norm _ hv
  have hx (i : ι) : |weights V A i| ≤ δ := by
    refine (Complex.abs_re_le_norm _).trans ((entry (Vᴴ*A*V) i i).trans ?_)
    apply (norm_mul_le ..).trans
    rw [hn,mul_one]
    exact (norm_mul_le ..).trans (by rw [l2_opNorm_conjTranspose,hn,one_mul];exact ha)
  have he : rt (H*A) = ∑ i, hh.isHermitian.eigenvalues i * weights V A i := by
    conv_lhs => arg 1; lhs; rw [←spec_id hh]
    exact rotate_trace _ _ _
  have ht : rt H = ∑ i, hh.isHermitian.eigenvalues i := by
    conv_lhs => rw [←spec_id hh,spec_rt]
    rfl
  rw [he,ht,mul_comm,Finset.sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (hh.eigenvalues_nonneg i)]
  exact mul_le_mul_of_nonneg_left (hx i) (hh.eigenvalues_nonneg i)

omit [DecidableEq κ] in
theorem jump_control (F : Matrix κ ι ℂ) (b : Bits ι) (hh : H.PosSemidef)
    (ha : ‖subgram F b - mask 0 b‖ ≤ δ) :
    |rt (H*subgram F b)-rt (H*mask 0 b)| ≤ δ*rt (H*mask 0 b) := by
  let D := mask 0 b
  let U := subgram F b
  have hd : Dᴴ=D := mask_star b
  have hi : D*D=D := mask_idem b
  have hu : D*U=U := by
    unfold U
    rw [subgram_factor,mask_star]
    change D*(D*_ *D) = _
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hi]
  have hu' : U*D=U := by
    unfold U
    rw [subgram_factor,Matrix.mul_assoc,mask_idem]
  have he : rt (D*H*Dᴴ*U) = rt (H*U) := by
    rw [hd,Matrix.mul_assoc,hu,rt,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,hu']
    rfl
  have he' : rt (D*H*Dᴴ)=rt (H*D) := by
    rw [hd,rt,trace_mul_cycle,hi,trace_mul_comm]
    rfl
  have hs := trace_bound (hh.mul_mul_conjTranspose_same D) ha
  change |rt (D*H*Dᴴ*(U-D))| ≤ _ at hs
  rw [Matrix.mul_sub,rt_sub,he,he',hd,Matrix.mul_assoc (D*H) D,hi] at hs
  rw [hd] at he'
  rw [he'] at hs
  exact hs

end Sampling

end ManovaMoments
