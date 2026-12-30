module

public import Proofs.HaarCoords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Haar
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : Submodule ℝ E} {x y z u v : E} {a b c d t r s L γ p η : ℝ}

open ConvexLaw
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {δ : ℝ} {H : Mat ι}

theorem ray_norm [Nonempty ι] (hd : 0 ≤ δ) (h : H.IsHermitian)
    (hh : ∀ V : Mat ι, Vᴴ*V=1 → ∀ i, |((Vᴴ*H*V) i i).re| ≤ δ) : ‖H‖ ≤ δ := by
  let V := (h.eigenvectorUnitary : Mat ι)
  have hu : Vᴴ*V = 1 := h.eigenvectorUnitary.2.1
  have hv : V*Vᴴ = 1 := h.eigenvectorUnitary.2.2
  have hn := rows_norm _ hv
  have hH : H = V * diagonal (fun i => (h.eigenvalues i:ℂ)) * Vᴴ := h.spectral_theorem
  have he : Vᴴ*H*V = diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    conv_lhs => lhs; rhs; rw [hH]
    rw [Matrix.mul_assoc,Matrix.mul_assoc _ Vᴴ,hu,Matrix.mul_one,←Matrix.mul_assoc,hu,Matrix.one_mul]
  have hx := hh V hu
  rw [he] at hx
  rw [hH]
  refine (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _)).trans ?_)
  rw [l2_opNorm_diagonal,l2_opNorm_conjTranspose,hn,one_mul,mul_one,
    pi_norm_le_iff_of_nonneg hd]
  simpa using hx

theorem success_of_quadratic [Nonempty ι] (F : Matrix κ ι ℂ) (S : Finset ι) (hd : 0 ≤ δ)
    (hh : ∀ x : ι → ℂ, (∀ j, j ∉ S → x j = 0) →
      |squared (F *ᵥ x)-squared x| ≤ δ*squared x) :
    bitsOf S ∈ Sampling.success F δ := by
  let b := bitsOf S
  apply ray_norm hd ((subgram_psd F b).isHermitian.sub (show (mask 0 b).IsHermitian from mask_star b))
  intro V hv i
  let W := mask 0 b * V
  have he : Vᴴ*(subgram F b - mask 0 b)*V = (F*W)ᴴ*(F*W) - Wᴴ*W := by
    rw [subgram,Matrix.mul_sub,Matrix.sub_mul]
    unfold W
    simp only [conjTranspose_mul,mask_star,Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (mask 0 b) (mask 0 b),mask_idem]
  rw [he,Matrix.sub_apply,diag_gram,diag_gram,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]
  have hw (j) : W j i = if j ∈ S then V j i else 0 := by
    simp [W,b,mask,diagonal_mul,bitsOf,bit,ite_mul]
  have hs : squared (fun j => W j i) ≤ 1 := by
    have hu := diag_gram V i
    rw [hv,Matrix.one_apply_eq,←Complex.ofReal_one,Complex.ofReal_inj] at hu
    rw [hu]
    refine sum_le_sum fun j _ => ?_
    change ‖W j i‖ ^2 ≤ ‖V j i‖^2
    rw [hw]
    split
    · exact le_rfl
    simp
  exact (hh (fun j => W j i) (fun j hj => by rw [hw,ite_eq_right hj])).trans
    (mul_le_of_le_one_right hd hs)


end Haar

end ManovaMoments
