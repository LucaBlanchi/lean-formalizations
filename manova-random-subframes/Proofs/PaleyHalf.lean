module

public import Proofs.Numerals
public import Proofs.PaleyZeros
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

attribute [local instance] twoAtLeastTwo in
def time (ρ : ℝ) := Bias.parameter (1/2) (1/2) ρ
attribute [local instance] twoAtLeastTwo in
def success (ρ : ℝ) := Bias.success (1/2) (1/2) (time ρ)
attribute [local instance] twoAtLeastTwo in
def X (ρ : ℝ) := Bias.xOf (1/2) (1/2) ρ
def multiplier (ρ : ℝ) := ρ*deriv X ρ

theorem interior (hr : 0 < ρ) :
    Bias.Interior (1/2) (1/2) (time ρ) ∧ Bias.snr (1/2) (1/2) (time ρ)=ρ := by
  obtain ⟨y,hy,-⟩ := benchmark_exists (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)<1/2) (by norm_num) hr
  obtain ⟨hi,hs,-⟩ := Bias.coordinates (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hr hy
  have hh := hi.inverse_parameter.1
  rw [hs] at hh
  rw [time,hh]
  exact ⟨hi,hs⟩

theorem reference (hr : 0 < ρ) : Benchmark (1/2) (1/2) ρ (success ρ) := by
  obtain ⟨hi,hs⟩ := interior hr
  have hh := hi.law
  rw [hs] at hh
  exact hh

theorem X_range (hr : 0 < ρ) : X ρ ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨(interior hr).1.w,(interior hr).1.x⟩

theorem X_surj (hx : x ∈ Set.Ioo (0:ℝ) 1) : ∃ ρ : ℝ, 0<ρ ∧ X ρ=x := by
  let t := 4*Real.sqrt x
  have hs : Real.sqrt x < 1 := by simpa using Real.sqrt_lt_sqrt hx.1.le hx.2
  have ht := Real.sqrt_pos.mpr hx.1
  have hi : Bias.Interior (1/2) (1/2) t := by
    constructor <;> norm_num [t,Bias.left,Bias.right] <;> linarith [hx.1]
  refine ⟨_,hi.rate,?_⟩
  rw [X,hi.x_value,Bias.weight]
  unfold t
  rw [mul_pow,Real.sq_sqrt hx.1.le]
  ring

theorem X_cont (hr : 0 < ρ) : ContinuousAt X ρ := by
  obtain ⟨hi,hs⟩ := interior hr
  have hh := hi.x_deriv
  rw [hs] at hh
  exact hh.continuousAt

theorem factor (hr : 0<ρ) :
    multiplier ρ=2*X ρ / Bias.elasticity (1/2) (1/2) (time ρ) := by
  obtain ⟨hi,hs⟩ := interior hr
  have hd := hi.x_deriv.deriv
  rw [hs] at hd
  change ρ * deriv (Bias.xOf (1/2) (1/2)) ρ = _
  rw [hd,mul_div_cancel₀ _ hr.ne']
  rfl

theorem factor_pos (hr : 0<ρ) : 0 < multiplier ρ := by
  rw [factor hr]
  exact div_pos (mul_pos two_pos (X_range hr).1) (zero_lt_one.trans_le (interior hr).1.elasticity_ge)

theorem factor_cont (hr : 0<ρ) : ContinuousAt multiplier ρ := by
  have hi := (interior hr).1
  have hh := hi.inverse_parameter
  rw [(interior hr).2] at hh
  have ht : ContinuousAt time ρ := by
    unfold time Bias.parameter
    have hc : Continuous (Bias.discriminant (1/2) (1/2)) := by unfold Bias.discriminant;fun_prop
    fun_prop (disch := exact hh.2.2.ne')
  have he : ContinuousAt (fun r => Bias.elasticity (1/2) (1/2) (time r)) ρ := by
    have hd := (mul_pos hi.l hi.r).ne'
    unfold Bias.elasticity Bias.left Bias.right Bias.weight
    fun_prop (disch := exact hd)
  have hc := ((X_cont hr).const_mul 2).div he (zero_lt_one.trans_le hi.elasticity_ge).ne'
  apply hc.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with r hr'
  exact factor hr'


end Paley

end ManovaMoments
