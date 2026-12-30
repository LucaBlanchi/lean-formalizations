module

public import Proofs.BiasAsymptotic
public import Proofs.BiasInterpolate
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

namespace Scenario
variable (u : Scenario a)

def L := Real.sqrt ((u.n:ℝ)-1)
def ψ := -(u.t:ℂ)*Real.sqrt (u.γ*(1-u.γ))

theorem density : Density u.p := ⟨u.box.prob.le,u.box.q.le⟩
theorem L_pos : 0 < u.L := Real.sqrt_pos.mpr (sub_pos.mpr u.frame.large)
theorem L_nz : (u.L:ℂ) ≠ 0 := by exact_mod_cast u.L_pos.ne'
theorem L_sq : u.L^2 = (u.n:ℝ)-1 := Real.sq_sqrt (sub_pos.mpr u.frame.large).le
theorem L_sqC : (u.L:ℂ)^2 = (u.n:ℂ)-1 := by exact_mod_cast u.L_sq

theorem scalar :
    -(u.t:ℂ)*amplitude u.n u.γ = u.ψ/u.L := by
  rw [ψ,amplitude,Real.sqrt_div (mul_pos u.box.g (sub_pos.mpr u.box.gc)).le,
    Complex.ofReal_div,←mul_div_assoc];rfl

theorem scalar_weight : u.ψ^2 * bernVar u.p = u.x := by
  have he : (Real.sqrt (u.γ*(1-u.γ)):ℂ)^2 = u.γ*(1-(u.γ:ℂ)) := by
    exact_mod_cast Real.sq_sqrt (mul_pos u.box.g (sub_pos.mpr u.box.gc)).le
  rw [ψ,mul_pow,he,x,weight,bernVar]
  push_cast;ring

theorem scalar_bound (a : ℝ) : Bound (fun u : Scenario a => u.ψ) := by
  refine Bound.of_le a⁻¹ fun u => ?_
  have hd : u.γ*(1-u.γ) ≤ 1 := by nlinarith [sq_nonneg (u.γ-1/2)]
  have he : Real.sqrt (u.γ*(1-u.γ)) ≤ 1 := by simpa using Real.sqrt_le_sqrt hd
  rw [ψ,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos u.box.pos,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_right u.box.pos.le he).trans u.box.tle

theorem x_norm : ‖(u.x:ℂ)‖ ≤ 1 := by
  rw [x,Complex.norm_real,Real.norm_eq_abs,abs_of_pos u.box.w]
  exact u.box.x.le
end Scenario

theorem shift_limit (a d : ℝ) : Tendsto (fun u : Scenario a => (u.n:ℝ)-d) (limit a) atTop :=
  tendsto_atTop_add_const_right _ (-d) (tendsto_natCast_atTop_atTop.comp (large_limit a))

theorem Linv (a : ℝ) : Tendsto (fun u : Scenario a => (u.L:ℂ)⁻¹) (limit a) (𝓝 0) := by
  simpa only [Function.comp_apply,Complex.ofReal_inv,Complex.ofReal_zero,Scenario.L] using
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (shift_limit a 1))).ofReal

theorem ratio_limit (a c d : ℝ) :
    Tendsto (fun u : Scenario a => ((u.n:ℝ)-c)/((u.n:ℝ)-d)) (limit a) (𝓝 1) := by
  have he := ((tendsto_inv_atTop_zero.comp (shift_limit a d)).const_mul (d-c)).const_add 1
  rw [mul_zero,add_zero] at he
  refine he.congr' ?_
  filter_upwards [(shift_limit a d).eventually (eventually_gt_atTop 0)] with u hu
  simp only [Function.comp_apply]
  field_simp
  ring

theorem ratioC_limit (a c d : ℝ) :
    Tendsto (fun u : Scenario a => ((u.n:ℂ)-c)/((u.n:ℂ)-d)) (limit a) (𝓝 1) := by
  simpa only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_one] using
    (ratio_limit a c d).ofReal


end Bias

end ManovaMoments
