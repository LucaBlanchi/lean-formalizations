module

public import Proofs.PairControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem col_step (B : Matrix κ ι ℂ) (b : Bits ι) (j : ι) (hj : b j = true) :
    (hole B b j:ℂ) • (W B (update b j false)*B) =
    (hole B b j:ℂ) • (W B b*B) + W B b*B*Matrix.single j j (1:ℂ)*leverage B b := by
  apply sub_eq_iff_eq_add'.mp
  have he := congrArg (fun Z => Z*B) (inverse_drop B b j hj)
  simpa only [smul_sub,Matrix.smul_mul,Matrix.sub_mul,conjTranspose_mul,
    (W_pos B b).isHermitian.eq,leverage,Matrix.mul_assoc] using he

theorem hole_step (B : Matrix κ ι ℂ) (b : Bits ι) (i j : ι) (hj : b j = true) :
    hole B b j * hole B (update b j false) i =
    hole B b j * hole B b i - ‖leverage B b i j‖^2 := by
  have he := congrArg (fun Z => Bᴴ*Z) (col_step B b j hj)
  simp only [Matrix.mul_add,Matrix.mul_smul,←Matrix.mul_assoc] at he
  change _ • leverage B (update b j false) = _ • leverage B b + leverage B b * _ * leverage B b at he
  have hh := congrArg (fun A : Mat ι => (A i i).re) he
  rw [Matrix.add_apply,single_entry,conj_flip (leverage_star B b) i j,Complex.mul_conj] at hh
  simp only [Matrix.smul_apply,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.normSq_eq_norm_sq] at hh
  unfold hole val coord leverage at *
  linarith

theorem lev2_step (B : Matrix κ ι ℂ) (b : Bits ι) (j : ι) (hj : b j = true) :
    ((hole B b j:ℂ)*(hole B b j:ℂ)) • leverage2 B (update b j false) =
    ((hole B b j:ℂ)*(hole B b j:ℂ)) • leverage2 B b +
    (hole B b j:ℂ) • (leverage2 B b * Matrix.single j j (1:ℂ) * leverage B b) +
    ((hole B b j:ℂ) • (leverage2 B b * Matrix.single j j (1:ℂ) * leverage B b))ᴴ +
    (leverage2 B b j j) • (leverage B b * Matrix.single j j (1:ℂ) * leverage B b) := by
  let P := W B b*B
  let H := leverage B b
  let J := Matrix.single j j (1:ℂ)
  have he := congrArg (fun Z => Zᴴ*Z) (col_step B b j hj)
  have ht : (P*J*H)ᴴ*(P*J*H) = leverage2 B b j j • (H*J*H) := by
    have hh := congrArg (fun Z => H*Z*H) (single_sandwich (Pᴴ*P) j)
    rw [conjTranspose_mul,conjTranspose_mul,show Jᴴ=J by simp [J],
      show Hᴴ=H from leverage_star B b]
    simpa only [J,P,leverage2,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc] using hh
  rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,ht,←add_assoc] at he
  simpa only [P,H,J,leverage2,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.mul_smul,
    Matrix.smul_mul,smul_smul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using he

end ManovaMoments
