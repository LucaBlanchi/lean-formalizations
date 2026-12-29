module

public import Proofs.Law
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-! A resolvent test for the mean square error. The input B has already
been multiplied by the square root of the signal-to-noise ratio. -/
@[expose] public section
noncomputable section
namespace ManovaMoments
open scoped ComplexOrder ComplexConjugate
open Matrix Finset Function

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def ridge (B : Matrix κ ι ℂ) (b : Bits ι) := (1:Mat κ) + B * mask 0 b * Bᴴ
def W (B : Matrix κ ι ℂ) (b : Bits ι) := (ridge B b)⁻¹
def coord (L : Matrix κ ι ℂ) (X : Mat κ) (B : Matrix κ ι ℂ) (i : ι) := (Lᴴ * X * B) i i
def val (L : Matrix κ ι ℂ) (X : Mat κ) (B : Matrix κ ι ℂ) (i : ι) := (coord L X B i).re

theorem ridge_pos (B : Matrix κ ι ℂ) (b : Bits ι) : PosDef (ridge B b) := by
  apply PosDef.one.add_posSemidef
  apply PosSemidef.mul_mul_conjTranspose_same
  refine posSemidef_diagonal_iff.mpr fun i => ?_
  cases h : b i <;> simp [bit]

theorem W_pos (B : Matrix κ ι ℂ) (b : Bits ι) : PosDef (W B b) := (ridge_pos B b).inv

theorem W_left (B : Matrix κ ι ℂ) (b : Bits ι) : ridge B b * W B b = 1 :=
  mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (ridge_pos B b).isUnit)
theorem W_right (B : Matrix κ ι ℂ) (b : Bits ι) : W B b * ridge B b = 1 :=
  nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (ridge_pos B b).isUnit)

variable {X : Mat κ}

omit [DecidableEq κ] [DecidableEq ι] in
theorem val_pos (hx : PosSemidef X) (L : Matrix κ ι ℂ) (i : ι) : 0 ≤ val L X L i :=
  (Complex.nonneg_iff.mp (hx.conjTranspose_mul_mul_same L).diag_nonneg).1

omit [DecidableEq κ] [DecidableEq ι] in
theorem coord_re (hx : PosSemidef X) (L : Matrix κ ι ℂ) (i : ι) :
    coord L X L i = val L X L i := by
  apply Complex.ext
  · rfl
  exact (Complex.nonneg_iff.mp (hx.conjTranspose_mul_mul_same L).diag_nonneg).2.symm

omit [DecidableEq κ] [DecidableEq ι] [Fintype ι] in
theorem coord_symm (hx : IsHermitian X) (L B : Matrix κ ι ℂ) (i : ι) :
    coord B X L i = conj (coord L X B i) := by
  have he : Bᴴ * X * L = (Lᴴ * X * B)ᴴ := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hx.eq,Matrix.mul_assoc]
  rw [coord,he]; rfl

omit [DecidableEq κ] [DecidableEq ι] in
theorem val_lower (hx : PosSemidef X) (L B : Matrix κ ι ℂ) (i : ι) (a : ℝ) :
    2*a*val L X B i - a^2*val B X B i ≤ val L X L i := by
  have h := val_pos hx (L - (a:ℂ) • B) i
  have hs : coord (L - (a:ℂ) • B) X (L - (a:ℂ) • B) i =
      coord L X L i - a*coord B X L i - a*(coord L X B i - a*coord B X B i) := by
    simp only [coord,conjTranspose_sub,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  unfold val at *
  rw [hs,coord_symm hx.isHermitian L B] at h
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
    zero_mul,sub_zero] at h
  linarith

omit [Fintype ι] in
theorem jump_mask (b : Bits ι) (i : ι) :
    mask 0 (update b i true) - mask 0 (update b i false) = Matrix.single i i (1:ℂ) := by
  ext j k
  by_cases h : j=k
  · subst k
    by_cases hj : j=i
    · simp [hj,mask,bit,Matrix.single]
    simp [mask,hj,Ne.symm hj,Matrix.single]
  simp [mask,diagonal_apply_ne _ h,Matrix.single,show ¬(i=j ∧ i=k) by grind]

theorem jump_W (B : Matrix κ ι ℂ) (b : Bits ι) (i : ι) :
    W B (update b i false) - W B (update b i true) =
      W B (update b i false) * (B * Matrix.single i i (1:ℂ) * Bᴴ) * W B (update b i true) := by
  have h : B * Matrix.single i i (1:ℂ) * Bᴴ =
      ridge B (update b i true) - ridge B (update b i false) := by
    rw [←jump_mask b i,Matrix.mul_sub,Matrix.sub_mul,ridge,ridge,add_sub_add_left_eq_sub]
  rw [h,Matrix.mul_sub,Matrix.sub_mul,W_right,Matrix.mul_assoc _ (ridge _ _),W_left,Matrix.mul_one,Matrix.one_mul]

theorem jump_coord (B L R : Matrix κ ι ℂ) (b : Bits ι) (i : ι) :
    coord L (W B (update b i false)) R i - coord L (W B (update b i true)) R i =
    coord L (W B (update b i false)) B i * coord B (W B (update b i true)) R i := by
  have h (U V : Mat ι) : (U * Matrix.single i i (1:ℂ) * V) i i = U i i * V i i := by
    rw [Matrix.mul_apply,sum_eq_single i]
    · simp
    · intro j _ hj
      rw [mul_single_apply_of_ne _ _ _ _ _ hj,zero_mul]
    · simp
  unfold coord
  rw [←Matrix.sub_apply,←Matrix.sub_mul,←Matrix.mul_sub,jump_W,←h]
  simp only [Matrix.mul_assoc]

end ManovaMoments
