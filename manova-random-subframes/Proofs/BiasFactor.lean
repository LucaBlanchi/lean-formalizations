module

public import Proofs.BiasObserved
public import Proofs.PowerSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

def c (γ p t : ℝ) := 1+γ*p*t
def divisor (γ p t : ℝ) (b : Bits ι) :=
  (1:Mat ι) - ((t*γ:ℝ):ℂ) • mask p b
def tilt (γ p t : ℝ) (b : Bits ι) :=
  ((-p/c γ p t:ℝ):ℂ) • (1:Mat ι) + ((1/(c γ p t*right γ p t):ℝ):ℂ) • mask 0 b

variable {F : Matrix κ ι ℂ}
namespace Interior
variable (h : Interior γ p t)
include h

theorem tilt_mul (b : Bits ι) : tilt γ p t b * divisor γ p t b = mask p b := by
  have hc : (c γ p t:ℂ) ≠ 0 := by exact_mod_cast h.gamma_pos.ne'
  have hr : (right γ p t:ℂ) ≠ 0 := by exact_mod_cast h.r.ne'
  have hc' : (c γ p t:ℂ) = 1+γ*p*t := by simp [c]
  have hr' : (right γ p t:ℂ) = 1-γ*(1-p)*t := by simp [right]
  unfold tilt divisor
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_one,Matrix.mul_smul,mask,mask,diagonal_mul_diagonal]
  ext i j
  by_cases hij : i=j
  · subst j
    cases hb : b i <;> simp [hb,bit] <;> field_simp <;> simp only [hc',hr'] <;> ring
  simp [hij]

theorem smaller (hf : Tight γ F) (b : Bits ι) :
    (1:Mat κ) + (((t*γ:ℝ):ℂ) • (F * tilt γ p t b)) * Fᴴ =
      ((left γ p t/c γ p t:ℝ):ℂ) • (1 + (snr γ p t:ℂ) • signal F b) := by
  have hc : (c γ p t:ℂ) ≠ 0 := by exact_mod_cast h.gamma_pos.ne'
  have hr : (right γ p t:ℂ) ≠ 0 := by exact_mod_cast h.r.ne'
  have hl : (left γ p t:ℂ) ≠ 0 := by exact_mod_cast h.l.ne'
  have hg : (γ:ℂ) ≠ 0 := by exact_mod_cast h.g.ne'
  have h1 : (1:ℂ)+(t*γ:ℝ)*((-p/c γ p t:ℝ)*((γ⁻¹:ℝ):ℂ)) = (left γ p t/c γ p t:ℝ) := by
    push_cast;field_simp;unfold c left;push_cast;ring
  have h2 : (t*γ:ℝ)*((1/(c γ p t*right γ p t):ℝ):ℂ) =
      (left γ p t/c γ p t:ℝ)*((snr γ p t:ℝ):ℂ) := by
    unfold snr;push_cast;field_simp
  rw [tilt,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,hf.cov h.g,smul_smul,smul_add,smul_smul,
    smul_smul,h2,←add_assoc,←h1,signal,ridge_product,add_smul,one_smul,smul_add,smul_smul]
  module

theorem det_factor (hf : Tight γ F) (b : Bits ι) :
    (pencil (off γ (gram γ F)) p t b).det =
      ((left γ p t/c γ p t:ℝ):ℂ)^Fintype.card κ *
        (1 + (snr γ p t:ℂ) • signal F b).det * (divisor γ p t b).det := by
  have he : pencil (off γ (gram γ F)) p t b =
      (1+ Fᴴ * (((t*γ:ℝ):ℂ) • (F*tilt γ p t b))) * divisor γ p t b := by
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,
      Matrix.mul_assoc,h.tilt_mul,pencil,off,gram,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.one_mul,smul_sub,smul_smul,smul_smul,Matrix.mul_assoc,divisor,Complex.ofReal_mul]
    abel
  rw [he,det_mul,det_one_add_mul_comm,h.smaller hf,det_smul]
end Interior


end Bias

end ManovaMoments
