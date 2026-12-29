module

public import Proofs.Variational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem decoder_small (B : Matrix κ ι ℂ) (b : Bits ι) :
    PosSemidef (1 - decoder B b * (decoder B b)ᴴ) := by
  let X := B*mask 0 b
  let K := decoder B b
  let Z := Xᴴ * W B b * X
  have hz : PosSemidef Z := (W_pos B b).posSemidef.conjTranspose_mul_mul_same X
  have hk : K*Kᴴ = Z-Z*Z := by
    have hu := decoder_res B b
    change 1-X*(Xᴴ*W B b) = W B b at hu
    have ht : Xᴴ * W B b * W B b * X = Z-Z*Z := by
      nth_rw 2 [←hu]
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Z,Matrix.mul_assoc]
    simpa only [K,decoder,conjTranspose_mul,conjTranspose_conjTranspose,(W_pos B b).isHermitian.eq,
      X,Matrix.mul_assoc] using ht
  change PosSemidef (1-K*Kᴴ)
  rw [hk]
  have hid : 1 - (Z-Z*Z) = (1-Z)ᴴ*(1-Z)+Z := by
    rw [conjTranspose_sub,conjTranspose_one,hz.isHermitian.eq,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one]; abel
  rw [hid]
  exact (posSemidef_conjTranspose_mul_self _).add hz

theorem decoder_norm (B H : Matrix κ ι ℂ) (b : Bits ι) :
    sqm (H * mask 0 b * decoder B b) ≤ sqm H := by
  have hk : mask 0 b * decoder B b = decoder B b := by
    rw [decoder,conjTranspose_mul,mask_star,←Matrix.mul_assoc,←Matrix.mul_assoc,mask_idem]
  rw [Matrix.mul_assoc,hk]
  have hh := ((decoder_small B b).mul_mul_conjTranspose_same H).trace_nonneg.1
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,←Matrix.mul_assoc H,Matrix.mul_assoc (H * _),
    ←conjTranspose_mul,trace_sub,trace_mul_comm,trace_mul_comm (H * _),Complex.sub_re] at hh
  exact sub_nonneg.mp hh

theorem trace_reflection (B H : Matrix κ ι ℂ) (b : Bits ι) :
    rt (W (B+H) b) + rt (W (B-H) b) ≤ 2*rt (W B b) + 2*sqm H := by
  let K := decoder B b
  refine (add_le_add (decoder_best _ _ K) (decoder_best _ _ K)).trans ?_
  rw [←decoder_score,score,score,score,Matrix.add_mul,Matrix.add_mul,Matrix.sub_mul,Matrix.sub_mul,
    ←sub_sub,←sub_add]
  have ht := sqm_reflect (1-B*mask 0 b*K) (H*mask 0 b*K)
  have he : sqm (H*mask 0 b*K) ≤ sqm H := decoder_norm _ _ _
  unfold K at *
  linarith

end ManovaMoments
