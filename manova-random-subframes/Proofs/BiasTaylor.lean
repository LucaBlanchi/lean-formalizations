module

public import Proofs.BiasTube
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Analytic.OfScalars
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

open scoped NNReal ENNReal
open Metric

def coeff (f : ℂ → ℂ) (c : ℂ) (j : ℕ) := iteratedDeriv j f c / j.factorial

def Series (f : ℂ → ℂ) (a : ℕ → ℂ) :=
  ∀ᶠ z in 𝓝 (0:ℂ), HasSum (fun j => a j*z^j) (f z)

variable {f g : ℂ → ℂ} {c : ℂ} {u v : ℕ → ℂ}

theorem Series.formal (h : Series f u) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ u) 0 := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp h
  let r : ℝ≥0 := ⟨ε/2,(half_pos hε).le⟩
  have hr : 0 < (r:ℝ) := half_pos hε
  have hh : (r:ℝ) < ε := half_lt_self hε
  have ht := he (y:=((r:ℝ):ℂ)) (by simp [abs_of_pos hr,hh])
  obtain ⟨M,hM⟩ := ht.summable.tendsto_atTop_zero.norm.bddAbove_range
  refine ⟨(r:ℝ≥0∞),FormalMultilinearSeries.le_radius_of_bound _ M ?_,
    ENNReal.coe_pos.mpr (show 0 < r from hr),?_⟩
  · intro j
    have hh' : ‖u j*((r:ℝ):ℂ)^j‖ ≤ M := hM ⟨j,rfl⟩
    simpa [FormalMultilinearSeries.ofScalars_norm,norm_pow,abs_of_pos hr] using hh'
  intro w hw
  rw [Metric.eball_coe] at hw
  simpa only [zero_add,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] using
    he ((mem_ball.mp hw).trans hh)

theorem Series.unique (h : Series f u) : coeff f 0 = u := by
  have he := h.formal.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries h.formal
  funext j
  simpa only [FormalMultilinearSeries.coeff_ofScalars,coeff] using congrArg (fun p => p.coeff j) he

theorem Series.sub (hf : Series f u) (hg : Series g v) :
    Series (fun z => f z-g z) (fun j => u j-v j) := by
  filter_upwards [hf,hg] with z h1 h2
  simp only [sub_mul]
  exact h1.sub h2

theorem cauchy_coeff (hr : 0 < R) (hf : DifferentiableOn ℂ f (closedBall c R))
    (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ C) (j : ℕ) :
    ‖coeff f c j‖ ≤ C/R^j := by
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
    (hf.mono closure_ball_subset_closedBall).diffContOnCl hb
  rw [coeff,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  exact he.trans_eq (by ring)

theorem sum_taylor (hf : DifferentiableOn ℂ f (ball c R)) (hz : z ∈ ball c R) :
    HasSum (fun j => coeff f c j * (z-c)^j) (f z) := by
  have h := Complex.hasSum_taylorSeries_on_ball hf hz
  simp only [smul_eq_mul] at h
  convert h using 1
  funext j;unfold coeff;ring

theorem disk_bound (hf : DifferentiableOn ℂ f (closedBall c R))
    (hr : 0 < R) (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ C) (j : ℕ) :
    ‖coeff f c j‖*(R/2)^j ≤ C*(1/2)^j := by
  refine (mul_le_mul_of_nonneg_right (cauchy_coeff hr hf hb j) (by positivity :
    0 ≤ (R/2)^j)).trans_eq ?_
  rw [div_pow,div_pow,one_pow];field_simp

theorem small_disk (hf : DifferentiableOn ℂ f (closedBall c R))
    (hr : 0 < R) (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ C) (hz : z ∈ closedBall c (R/2)) :
    ‖f z‖ ≤ ∑' j, ‖coeff f c j‖*(R/2)^j := by
  have hu := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left C
  have hs := Summable.of_nonneg_of_le (fun j => by positivity) (disk_bound hf hr hb) hu
  have hz' := mem_closedBall_iff_norm.mp hz
  have h1 := sum_taylor (hf.mono ball_subset_closedBall)
    (mem_ball_iff_norm.mpr (hz'.trans_lt (half_lt_self hr)))
  refine h1.norm_le_of_bounded hs.hasSum ?_
  intro j
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz' _) (norm_nonneg _)

end Bias

end ManovaMoments
