module

public import Proofs.PaleySupply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Paley
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s t x y ρ a δ R : ℝ} {z : ℂ} {Q : Mat ι}

variable {l : ℕ} {w : Sample l}

def shrink (n x : ℝ) := 1-x/n
def amplify (n x : ℝ) := x / shrink n x

theorem finite_det (hw : supplied w) (hs : s ∈ Set.Icc (0:ℝ) 1) (hx : 0 ≤ x)
    (hu : 0 < shrink (orderAt l) x) :
    (1-(x:ℂ) • Bias.square (w.Q s)).det =
      ((shrink (orderAt l) x ^ orderAt l * D s (amplify (orderAt l) x):ℝ):ℂ) := by
  let c : ℂ := shrink (orderAt l) x
  let n : ℂ := orderAt l
  let H := w.Q s
  have hc : c ≠ 0 := by unfold c;exact_mod_cast hu.ne'
  have he : Bias.square H = n⁻¹ • entrySquare H := by
    ext i j
    rw [Bias.square,of_apply,Matrix.smul_apply,smul_eq_mul,entrySquare,of_apply,w.cols,div_eq_inv_mul]
  have hb : (x:ℂ)*n⁻¹ = 1-c := by unfold c n shrink;push_cast;ring
  have hh : 1-(x:ℂ) • Bias.square H =
      c • (1 - ((amplify (orderAt l) x:ℂ) / n) • (entrySquare H - 1)) := by
    have hg : c*((amplify (orderAt l) x:ℂ) / n) = 1-c := by
      rw [←hb,amplify,Complex.ofReal_div,←mul_div_assoc,mul_div_cancel₀ _ hc,div_eq_mul_inv]
    rw [he,smul_smul,hb,smul_sub,smul_smul,hg,smul_sub]
    module
  rw [hh,det_smul,w.cols,Complex.ofReal_mul,Complex.ofReal_pow,
    ←hw s hs (amplify (orderAt l) x) (div_nonneg hx hu.le),transformed,w.cols]

def finiteLog (m : Option ℕ) (s n x : ℝ) :=
  Bias.rational m x - (n * Real.log (shrink n x) + Real.log (D s (amplify n x))) / 2

theorem log_formula (hw : supplied w) (hs : s ∈ Set.Icc (0:ℝ) 1) (hx : 0 ≤ x)
    (hu : 0 < shrink (orderAt l) x) (hd : 0 < D s (amplify (orderAt l) x)) (m : Option ℕ) :
    Bias.logBias m (w.Q s) x = finiteLog m s (orderAt l) x := by
  rw [Bias.logBias,finite_det hw hs hx hu,Complex.ofReal_re,Real.log_mul
    (pow_pos hu _).ne' hd.ne',Real.log_pow,finiteLog,Bias.rational]
  ring


end Paley

end ManovaMoments
