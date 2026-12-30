module

public import Proofs.BiasEstimate
public import Proofs.BiasInverse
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
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ}  {b : Bits ι}

/-- A frame, a sampling law, and one point in a fixed uniform range of parameters. -/
structure Scenario (a : ℝ) where
  I : Type
  K : Type
  [fi : Fintype I]
  [fk : Fintype K]
  [di : DecidableEq I]
  [dk : DecidableEq K]
  γ : ℝ
  p : ℝ
  t : ℝ
  m : Option ℕ
  F : Matrix K I ℂ
  large : 1 < Fintype.card I
  etf : ETF γ F
  box : Box a γ p t
  law : admissible (Fintype.card I) p m

namespace Scenario

attribute [instance] fi fk di dk
variable (u : Scenario a)
instance : Nonempty u.I := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt u.large)

def n := Fintype.card u.I
def P := gram u.γ u.F
def Q := phase u.γ u.P
def A := off u.γ u.P
def x := weight u.γ u.p u.t

theorem frame : Frame u.γ u.P := u.etf.frame u.box.g u.box.gc u.large
theorem phases : Phases u.Q := u.frame.phases

def analytic (z : ℂ) := signalBias u.m u.P u.γ u.p u.t z - u.phases.model u.m u.x z
def discrepancy (j : ℕ) := observed u.m u.A u.p u.t j - predicted u.m u.Q u.x j

theorem analytic_zero : u.analytic 0 = 0 := by
  rw [analytic,u.phases.model_zero,sub_zero]
  unfold signalBias
  cases u.m <;> simp [avg,mean,layerMean,response,core]

theorem coefficient : coeff u.analytic 0 = u.discrepancy :=
  ((u.box.series u.frame.flat u.m).sub (u.phases.model_series u.m u.x)).unique

def bound (a : ℝ) := allowance a * 4 + 48*layerRate (ceiling a) + envelope a

theorem uniform (hz : z ∈ tube a) :
    DifferentiableAt ℂ u.analytic z ∧ ‖u.analytic z‖ ≤ bound a := by
  refine ⟨(u.box.diff_signal u.frame.flat hz u.m).fun_sub (u.phases.model_diff u.m u.box hz),
    (norm_sub_le ..).trans (add_le_add ((u.box.both u.frame.flat hz u.law).trans ?_)
      (u.phases.model_norm u.m u.box hz))⟩
  exact add_le_add (mul_le_mul_of_nonneg_left u.frame.small_energy
    (by unfold allowance;positivity : 0 ≤ allowance a)) le_rfl

end Scenario

def limit (a : ℝ) : Filter (Scenario a) := Filter.comap Scenario.n atTop

theorem large_limit (a : ℝ) : Tendsto Scenario.n (limit a) atTop := tendsto_comap

theorem propagation (h : ∀ j : ℕ, Tendsto (fun u : Scenario a => u.discrepancy j)
    (limit a) (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ u : Scenario a, N ≤ u.n →
      ∀ r ∈ Set.Icc (0:ℝ) 1, ‖u.analytic r‖ ≤ ε*r := by
  by_contra! hh
  choose v hn hw using hh
  have ht : Tendsto v atTop (limit a) :=
    tendsto_comap_iff.mpr (tendsto_atTop_mono hn tendsto_id)
  have hf : Family (fun n => (v n).analytic) a (Scenario.bound a) := fun n _ => (v n).uniform
  have hv : Vanish (fun n => (v n).analytic) 0 := by
    intro j
    simp_rw [Scenario.coefficient]
    exact (h j).comp ht
  obtain ⟨k,hk⟩ := (hf.scale_bound (v 0).box.positive hv (fun n => (v n).analytic_zero) he).exists
  obtain ⟨r,hr,hb⟩ := hw k
  exact hb.not_ge (hk r hr)


end Bias

end ManovaMoments
