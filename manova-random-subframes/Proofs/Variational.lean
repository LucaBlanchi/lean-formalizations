module

public import Proofs.Steady
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def sqm (Z : Matrix κ ι ℂ) := rt (Zᴴ * Z)

omit [DecidableEq ι] [DecidableEq κ] in
theorem sqm_nonneg (Z : Matrix κ ι ℂ) : 0 ≤ sqm Z :=
  ((posSemidef_conjTranspose_mul_self Z).trace_nonneg).1

omit [DecidableEq ι] [DecidableEq κ] in
theorem sqm_reflect (Z U : Matrix κ ι ℂ) :
    sqm (Z+U) + sqm (Z-U) = 2*sqm Z + 2*sqm U := by
  simp only [sqm,conjTranspose_add,conjTranspose_sub,Matrix.add_mul,Matrix.sub_mul,
    Matrix.mul_add,Matrix.mul_sub,rt_add,rt_sub];ring

def decoder (B : Matrix κ ι ℂ) (b : Bits ι) := (B*mask 0 b)ᴴ * W B b
def score (X : Matrix κ ι ℂ) (G : Matrix ι κ ℂ) := sqm (1-X*G) + sqm G

theorem decoder_res (B : Matrix κ ι ℂ) (b : Bits ι) :
    1-B*mask 0 b*decoder B b = W B b := by
  have hu := W_left B b
  rw [ridge,Matrix.add_mul,Matrix.one_mul,←ridge_product,Matrix.mul_assoc] at hu
  exact sub_eq_of_eq_add hu.symm

theorem decoder_score (B : Matrix κ ι ℂ) (b : Bits ι) :
    score (B*mask 0 b) (decoder B b) = rt (W B b) := by
  rw [score,decoder_res,sqm,sqm,decoder,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc,←rt_add,←Matrix.mul_add]
  have hw := decoder_res B b
  rw [show W B b+B*mask 0 b*((B*mask 0 b)ᴴ * W B b) = 1 from (sub_eq_iff_eq_add.mp hw).symm,
    Matrix.mul_one,(W_pos B b).isHermitian.eq]

theorem decoder_best (B : Matrix κ ι ℂ) (b : Bits ι) (G : Matrix ι κ ℂ) :
    rt (W B b) ≤ score (B*mask 0 b) G := by
  let X := B*mask 0 b
  let K := decoder B b
  let H := G-K
  have he : G=K+H := by unfold H; abel
  rw [←decoder_score,he,score,score,Matrix.mul_add,←sub_sub,decoder_res]
  have kx : K = Xᴴ * W B b := rfl
  change sqm _ + sqm K ≤ sqm (W B b-X*H)+sqm (K+H)
  simp only [kx,sqm,conjTranspose_add,conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_assoc,rt_add,rt_sub]
  have ha := sqm_nonneg (X*H)
  have hc := sqm_nonneg H
  simp only [sqm,conjTranspose_mul,Matrix.mul_assoc] at ha hc
  linarith

end ManovaMoments
