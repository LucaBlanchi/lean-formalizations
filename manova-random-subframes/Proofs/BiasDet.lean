module

public import Proofs.BiasFactor
public import Proofs.BiasJacobi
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

def diagonalFactor (γ p t : ℝ) (b : Bits ι) :=
  ∏ i, if b i then right γ p t else c γ p t

theorem divisor_det (γ p t : ℝ) (b : Bits ι) :
    (divisor γ p t b).det = (diagonalFactor γ p t b:ℂ) := by
  rw [divisor,mask,←diagonal_smul,←diagonal_one,diagonal_sub,det_diagonal,diagonalFactor,
    Complex.ofReal_prod]
  exact prod_congr rfl fun i _ => by cases hb : b i <;> simp [hb,bit,c,right] <;> ring

variable {F : Matrix κ ι ℂ}
namespace Interior
variable (h : Interior γ p t)
include h

omit [DecidableEq ι] in
theorem diags (b : Bits ι) :
    0 < diagonalFactor γ p t b ∧ Real.log (diagonalFactor γ p t b) =
      Fintype.card ι * Real.log (c γ p t) + pop b * (Real.log (right γ p t)-Real.log (c γ p t)) := by
  have hh (i : ι) : 0 < if b i then right γ p t else c γ p t := by
    split;exact h.r;exact h.gamma_pos
  refine ⟨prod_pos (fun i _ => hh i),?_⟩
  rw [diagonalFactor,Real.log_prod (fun i _ => (hh i).ne'),pop_sum,Finset.sum_mul,
    ← card_univ,←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases b i <;> simp

theorem pencil_det (hf : Tight γ F) (b : Bits ι) :
    0 < (pencil (off γ (gram γ F)) p t b).det ∧
    pencilCost (off γ (gram γ F)) p t b =
      -(logPower F b (snr γ p t) +
        Fintype.card κ * Real.log (left γ p t/c γ p t) +
        Fintype.card ι * Real.log (c γ p t) +
        pop b*(Real.log (right γ p t)-Real.log (c γ p t))) := by
  have hs : 0 < (1+(snr γ p t:ℂ) • signal F b).det := by
    rw [←scaled_ridge F b _ h.rate.le]
    exact (ridge_pos _ _).det_pos
  have hd := (h.diags b).1
  have hl : 0 < left γ p t/c γ p t := div_pos h.l h.gamma_pos
  rw [pencilCost,h.det_factor hf,divisor_det,← Complex.ofReal_pow]
  constructor
  · exact mul_pos (mul_pos (by exact_mod_cast pow_pos hl (Fintype.card κ)) hs)
      (by exact_mod_cast hd)
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero]
  have hs' := (Complex.pos_iff.mp hs).1
  rw [Real.log_mul (mul_pos (pow_pos hl _) hs').ne' hd.ne',Real.log_mul (pow_pos hl _).ne' hs'.ne',
    Real.log_pow,(h.diags b).2,logPower]
  ring

theorem law_expression :
    p*logLaw γ p (success γ p t) =
      -(γ * Real.log (left γ p t/c γ p t) + Real.log (c γ p t) +
      p*(Real.log (right γ p t)-Real.log (c γ p t))) := by
  have hc : 0 < c γ p t := h.gamma_pos
  obtain ⟨h1,h2,h3⟩ := h.factors
  rw [logLaw,h1,h2,h3]
  rw [←c]
  rw [Real.log_div one_ne_zero hc.ne',Real.log_one,Real.log_div h.r.ne' hc.ne']
  have hp := h.prob
  field_simp
  ring

end Interior


end Bias

end ManovaMoments
