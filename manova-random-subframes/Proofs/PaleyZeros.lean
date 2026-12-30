module

public import Proofs.PaleyOrdering
public import Mathlib.Analysis.Complex.ExponentialBounds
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

def fixed (x : ℝ) := -(x^2 + Real.log (D (1/100) x))/2

theorem fixed_identity (k : ℕ) (hx : x < 1) : B (some k) (1/100) x=fixed x := by
  have hh := sub_pos.mpr hx
  simp only [B,Bias.rational,Bias.fixedTerm,Option.isSome_some,ite_true,fixed]
  field_simp
  ring

theorem fixed_deriv (hx : x ∈ Set.Ico (0:ℝ) 1) :
    HasDerivAt fixed (B' (some 0) (1/100) x) x := by
  apply (B_deriv _ (by norm_num : (0:ℝ)≤1/100) hx).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hx.2] with y hy
  exact (fixed_identity 0 hy).symm

theorem fixed_cont : ContinuousOn fixed (Set.Icc (0:ℝ) 1) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hd := (D_deriv (1/100) x).continuousAt.log (D_pos (by norm_num) hx).ne'
  unfold fixed
  fun_prop

theorem fixed_zero : fixed 0=0 := by simp [fixed,D,u]

theorem fixed_neg : fixed (1/4)<0 := by
  have hh : 1 < D (1/100) (1/4) := by norm_num [D,coeff,u]
  unfold fixed
  linarith [Real.log_pos hh]

theorem fixed_pos : 0 < fixed 1 := by
  have hh : D (1/100) 1 < 1/3 := by norm_num [D,coeff,u]
  have hg : Real.log (D (1/100) 1) < -1 := by
    apply (Real.log_lt_iff_lt_exp (D_pos (by norm_num) (by constructor <;> norm_num))).mpr
    rw [Real.exp_neg,←one_div]
    exact hh.trans (one_div_lt_one_div_of_lt (Real.exp_pos _) Real.exp_one_lt_three)
  unfold fixed
  linarith

theorem fixed_zeros :
    (∃ x ∈ Set.Ioo (0:ℝ) 1, B (some 0) (1/100) x=0) ∧
    (∃ x ∈ Set.Ioo (0:ℝ) 1, B' (some 0) (1/100) x=0) := by
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc (by norm_num : (1:ℝ)/4≤1)
    (fixed_cont.mono (Set.Icc_subset_Icc_left (by norm_num)))
    (show (0:ℝ) ∈ Set.Icc (fixed (1/4)) (fixed 1) from ⟨fixed_neg.le,fixed_pos.le⟩)
  have hl : 0<x := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) hx.1
  have hr := hx.2.lt_of_ne (by rintro rfl;exact fixed_pos.ne hx'.symm)
  refine ⟨⟨x,⟨hl,hr⟩,(fixed_identity _ hr).trans hx'⟩,?_⟩
  obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope fixed (B' (some 0) (1/100)) hl
    (fixed_cont.mono (Set.Icc_subset_Icc_right hr.le))
    (fun z hz => fixed_deriv ⟨hz.1.le,hz.2.trans hr⟩)
  exact ⟨y,⟨hy.1,hy.2.trans hr⟩,by rw [hy',hx',fixed_zero,sub_zero,zero_div]⟩


end Paley

end ManovaMoments
