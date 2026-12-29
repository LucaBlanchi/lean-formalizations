module

public import Proofs.Ridge
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open scoped ComplexOrder ComplexConjugate
open Matrix Finset Function

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem val_range (B : Matrix κ ι ℂ) (b : Bits ι) (i : ι) :
    0 ≤ val B (W B (update b i true)) B i ∧ val B (W B (update b i true)) B i < 1 := by
  refine ⟨val_pos (W_pos _ _).posSemidef _ _,?_⟩
  have he := jump_coord B B B b i
  rw [coord_re (W_pos _ _).posSemidef,coord_re (W_pos _ _).posSemidef] at he
  have ha := congrArg Complex.re he
  simp at ha
  by_contra! h
  have h0 := val_pos (W_pos B (update b i false)).posSemidef B i
  nlinarith

theorem jump_val (B L : Matrix κ ι ℂ) (b : Bits ι) (i : ι) (r : ℝ) :
    2*r*val L (W B (update b i true)) B i - r^2*(1-val B (W B (update b i true)) B i) ≤
    val L (W B (update b i false)) L i - val L (W B (update b i true)) L i := by
  let U := W B (update b i true)
  let V := W B (update b i false)
  let a := 1 - val B U B i
  let c := coord L V B i
  have ha : 0 ≤ a := sub_nonneg.mpr (val_range B b i).2.le
  have hc : coord L U B i = c*a := by
    have he := jump_coord B L B b i
    rw [coord_re (W_pos _ _).posSemidef B i] at he
    change c - coord L U B i = c*(val B U B i:ℂ) at he
    unfold a
    rw [Complex.ofReal_sub,Complex.ofReal_one,mul_sub,mul_one]
    rw [eq_sub_iff_add_eq]; exact sub_eq_iff_eq_add'.mp he |>.symm
  have he : val L V L i - val L U L i = (c.re^2+c.im^2)*a := by
    have hh := jump_coord B L L b i
    change coord L V L i - coord L U L i = c * coord B U L i at hh
    rw [coord_symm (W_pos _ _).isHermitian L B,hc] at hh
    unfold val
    rw [←Complex.sub_re,hh]
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  change 2*r*(coord L U B i).re - r^2*a ≤ _
  rw [he,hc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  nlinarith [mul_nonneg ha (sq_nonneg (c.re-r)),mul_nonneg ha (sq_nonneg c.im)]

theorem cond_test (B L : Matrix κ ι ℂ) (b : Bits ι) (i : ι)
    (p a r : ℝ) (hq : p ≤ 1) :
    2*(a+(1-p)*r)*val L (W B (update b i true)) B i -
      a^2*val B (W B (update b i true)) B i - (1-p)*r^2*(1-val B (W B (update b i true)) B i) ≤
    p*val L (W B (update b i true)) L i + (1-p)*val L (W B (update b i false)) L i := by
  have h := val_lower (W_pos B (update b i true)).posSemidef L B i a
  have h' := mul_le_mul_of_nonneg_left (jump_val B L b i r) (sub_nonneg.mpr hq)
  linarith

end ManovaMoments
