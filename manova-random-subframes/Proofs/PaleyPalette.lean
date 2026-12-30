module

public import Proofs.PaleyIncidence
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

def curve (s : ℝ) : ℂ := (Real.sqrt (1-s):ℂ) + (Real.sqrt s:ℂ)*Complex.I

theorem curve_cont : Continuous curve := by unfold curve;fun_prop

theorem curve_mul (hs : s ∈ Set.Icc (0:ℝ) 1) : curve s*conj (curve s)=1 := by
  have ha : (Real.sqrt s:ℂ)^2=s := by exact_mod_cast Real.sq_sqrt hs.1
  have hb : (Real.sqrt (1-s):ℂ)^2 = 1-s := by exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hs.2)
  simp only [curve,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  linear_combination hb+ha-(Real.sqrt s:ℂ)^2*Complex.I_sq

theorem curve_unit (hs : s ∈ Set.Icc (0:ℝ) 1) : ‖curve s‖=1 := by
  have hh := congrArg (fun z : ℂ => ‖z‖) (curve_mul hs)
  rw [norm_mul,Complex.norm_conj,norm_one] at hh
  nlinarith [norm_nonneg (curve s)]

theorem curve_sum (hs : s ∈ Set.Icc (0:ℝ) 1) :
    curve s ^ 2 + conj (curve s) ^ 2 = 2-4*s := by
  have ha : (Real.sqrt s:ℂ)^2=s := by exact_mod_cast Real.sq_sqrt hs.1
  have hb : (Real.sqrt (1-s):ℂ)^2 = 1-s := by exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hs.2)
  simp only [curve,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  linear_combination 2*hb-2*ha+2*(Real.sqrt s:ℂ)^2*Complex.I_sq

theorem small_det (hs : s ∈ Set.Icc (0:ℝ) 1) (c : ℂ) :
    (1-c • (palette (curve s) * diagonal sizes)).det = 1 - 42*c + 3200*s*c^3 := by
  have he : curve s ^ 2 * conj (curve s) ^ 2 = 1 := by rw [←mul_pow,curve_mul hs,one_pow]
  norm_num [det_fin_three,Matrix.sub_apply,Matrix.smul_apply,mul_diagonal,palette,sizes,
    one_apply,shade]
  linear_combination (-40*c^2+800*c^3)*he-800*c^3*curve_sum hs


end Paley

end ManovaMoments
