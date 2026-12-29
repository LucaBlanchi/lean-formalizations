module

public import Proofs.Drop
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem single_sandwich (A : Mat ι) (i : ι) :
    Matrix.single i i (1:ℂ) * A * Matrix.single i i (1:ℂ) = A i i • Matrix.single i i (1:ℂ) := by
  ext j k
  by_cases hk : k=i
  · subst k
    by_cases hj : j=i
    · subst j;simp [mul_single_apply_same,single_mul_apply_same]
    rw [mul_single_apply_same,single_mul_apply_of_ne _ _ _ _ _ hj];simp [Matrix.single,Ne.symm hj]
  rw [mul_single_apply_of_ne _ _ _ _ _ hk];simp [Matrix.single,Ne.symm hk]


omit [Fintype κ] in
theorem ridge_drop (B : Matrix κ ι ℂ) (b : Bits ι) (i : ι) (hi : b i = true) :
    ridge B (update b i false) = ridge B b-B * Matrix.single i i (1:ℂ) * Bᴴ := by
  have hh := jump_mask b i
  rw [←hi,update_eq_self] at hh
  rw [←hh,Matrix.mul_sub,Matrix.sub_mul,ridge,ridge];abel

theorem inverse_drop (B : Matrix κ ι ℂ) (b : Bits ι) (i : ι) (hi : b i = true) :
    (hole B b i:ℂ) • (W B (update b i false)-W B b) =
    (W B b * B) * Matrix.single i i (1:ℂ) * (W B b * B)ᴴ := by
  let R := ridge B b
  let J := Matrix.single i i (1:ℂ)
  let X := W B b
  let L := B*J*Bᴴ
  have he : J * (Bᴴ*X*B) * J = (val B X B i:ℂ) • J := by
    rw [←coord_re (W_pos B b).posSemidef,coord]
    exact single_sandwich _ _
  have hs : L*X*L = (val B X B i:ℂ) • L := by
    have hh := congrArg (fun Z => B*Z*Bᴴ) he
    simpa only [L,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc] using hh
  have ha : (R-L)*(W B (update b i false)-X) = L*X := by
    unfold R L X
    rw [Matrix.mul_sub,←ridge_drop B b i hi,W_left,ridge_drop B b i hi,Matrix.sub_mul,W_left,
      sub_sub_cancel]
  have hx : (X*B)*J*(X*B)ᴴ=X*L*X := by
    unfold L X
    rw [conjTranspose_mul,(W_pos B b).isHermitian.eq]
    simp only [Matrix.mul_assoc]
  rw [show (W B b*B)*Matrix.single i i (1:ℂ)*(W B b*B)ᴴ = _ from hx]
  have hu : R-L = ridge B (update b i false) := (ridge_drop B b i hi).symm
  have ht : (R-L)*(X*L*X) = (hole B b i:ℂ) • (L*X) := by
    rw [Matrix.sub_mul,←Matrix.mul_assoc,←Matrix.mul_assoc,
      show R*X=1 from W_left B b,Matrix.one_mul,←Matrix.mul_assoc L,←Matrix.mul_assoc L,hs,
      Matrix.smul_mul,hole,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
  have hv : (R-L)*((hole B b i:ℂ) • (W B (update b i false)-W B b)) = (R-L)*(X*L*X) := by
    rw [ht,Matrix.mul_smul];exact congrArg (fun Z => (hole B b i:ℂ) • Z) ha
  have hw := congrArg (fun Z => W B (update b i false)*Z) hv
  simpa only [hu,←Matrix.mul_assoc,W_right,Matrix.one_mul] using hw

theorem trace_drop (B : Matrix κ ι ℂ) (b : Bits ι) (i : ι) (hi : b i = true) :
    rt (W B (update b i false))-rt (W B b) = dropGain B b i := by
  have hv := congrArg rt (inverse_drop B b i hi)
  rw [rt_smul,rt_sub] at hv; unfold rt at hv; rw [trace_mul_cycle,trace_mul_single] at hv
  rw [dropGain,eq_div_iff (hole_range B b i hi).1.ne',mul_comm]
  simpa only [rt,leverage2,MulOpposite.op_one,one_smul] using hv

theorem log_drop (B : Matrix κ ι ℂ) (b : Bits ι) (i : ι) (hi : b i = true) :
    Real.log (ridge B b).det.re-Real.log (ridge B (update b i false)).det.re =
    -Real.log (hole B b i) := by
  let u := fun j => -B j i
  let v := fun j => Bᴴ i j
  have he : ridge B (update b i false) = ridge B b+replicateCol Unit u*replicateRow Unit v := by
    rw [ridge_drop B b i hi,sub_eq_add_neg]
    congr 1;ext j k
    rw [Matrix.neg_apply,single_entry];simp [Matrix.mul_apply,u,v]
  have hv : (1+replicateRow Unit v*(ridge B b)⁻¹*replicateCol Unit u).det = (hole B b i:ℂ) := by
    rw [Matrix.det_eq_elem_of_subsingleton _ (),hole,Complex.ofReal_sub,Complex.ofReal_one,
      ←coord_re (W_pos _ _).posSemidef,coord,W]
    simp [Matrix.mul_apply,u,v,← Finset.sum_neg_distrib,sub_eq_add_neg]
  have hp := (ridge_pos B b).det_pos
  rw [he,det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr hp.ne'),hv,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Real.log_mul (Complex.pos_iff.mp hp).1.ne' (hole_range B b i hi).1.ne']
  ring

end ManovaMoments
