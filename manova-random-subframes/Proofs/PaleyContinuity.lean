module

public import Proofs.PaleyConvergence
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

variable {F : ℝ → Matrix κ ι ℂ}

theorem log_cont (hf : Continuous F) (hr : 0<ρ) (b : Bits ι) :
    Continuous (fun s => logPower (F s) b ρ) := by
  let G (s : ℝ) := ((Real.sqrt ρ:ℝ):ℂ) • F s
  have hg : Continuous G := by unfold G;fun_prop
  have hc : Continuous (fun s => ridge (G s) b) :=
    continuous_const.add ((hg.matrix_mul continuous_const).matrix_mul hg.matrix_conjTranspose)
  unfold logPower
  simp_rw [←scaled_ridge _ _ _ hr.le]
  exact (Complex.continuous_re.comp hc.matrix_det).log (fun s =>
    (Complex.pos_iff.mp (ridge_pos _ _).det_pos).1.ne')

theorem erasure_cont (hf : Continuous F) (b : Bits ι) :
    Continuous (fun s => rt (mask 0 b * (normal (F s*mask 0 b))⁻¹)) := by
  have hc : Continuous (fun s => ridge (F s) b) :=
    continuous_const.add ((hf.matrix_mul continuous_const).matrix_mul hf.matrix_conjTranspose)
  have hg : Continuous (fun s => W (F s) b) := by
    refine continuous_iff_continuousAt.mpr fun s =>
      (continuousAt_matrix_inv (ridge (F s) b) ?_).comp (f:=fun s => ridge (F s) b) hc.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (ridge_pos _ _).det_pos.ne'
  simp_rw [trace_selected]
  refine continuous_const.sub (continuous_const.sub (Complex.continuous_re.comp ?_))
  exact continuous_finsetSum _ fun i _ => hg.matrix_elem i i

theorem fixed_continuous {l : ℕ} (w : Sample l) (e : Bool) (hr : 0<ρ) :
    Continuous (statistic w e true ρ) := by
  let G (s : ℝ) := ((Real.sqrt ρ:ℝ):ℂ) • w.F s
  have hc := w.cont
  have hg : Continuous G := by unfold G;fun_prop
  have h1 : Continuous (fun s => uniformCapacity (rankAt l) (w.F s) ρ) := by
    unfold uniformCapacity ave
    exact ((continuous_finsetSum _ (fun S _ => log_cont hc hr (bitsOf S))).div_const _).div_const _
  have h2 : Continuous (fun s => uniformErasure (rankAt l) (G s)) := by
    unfold uniformErasure ave
    exact ((continuous_finsetSum _ (fun S _ => erasure_cont hg (bitsOf S))).div_const _).div_const _
  cases e
  · exact continuous_const.mul (continuous_const.sub h1)
  exact continuous_const.mul (h2.sub continuous_const)

end Paley

end ManovaMoments
