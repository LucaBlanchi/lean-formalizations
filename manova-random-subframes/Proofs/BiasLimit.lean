module

public import Proofs.BiasCount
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

open scoped Classical

theorem near_even (a : ℝ) (r : ℕ) [NeZero r] :
    Near (fun u : Scenario a => observed u.m u.A u.p u.t (2*r))
      (fun u => predicted u.m u.Q u.x (2*r)) := by
  simp_rw [observed_sum,←sum_share]
  exact Near.sum univ (fun s u => piece u s) share (fun s _ => near_share a s)

theorem near_odd (a : ℝ) (j : ℕ) [NeZero j] (hj : j%2=1) :
    Near (fun u : Scenario a => observed u.m u.A u.p u.t j)
      (fun u => predicted u.m u.Q u.x j) := by
  have hh (s : Pattern j) (_ : s ∈ univ) :
      Near (fun u : Scenario a => piece u s) (fun _ => 0) := by
    have hu := bad_piece a (f:=Quotient.mk s) Quotient.mk_surjective (Or.inr hj)
    rwa [show Setoid.ker (Quotient.mk s) = s from Setoid.ker_mk_eq _] at hu
  simpa [predicted,hj,observed_sum] using
    Near.sum univ (fun s u => piece u s) (fun _ _ => 0) hh

theorem match_coefficients (a : ℝ) (j : ℕ) :
    Tendsto (fun u : Scenario a => u.discrepancy j) (limit a) (𝓝 0) := by
  by_cases hj : j=0
  · simp [hj,Scenario.discrepancy,observed,predicted,loopTerm,countTerm,tendsto_const_nhds]
  have : NeZero j := ⟨hj⟩
  by_cases h : j%2=1
  · exact near_odd a j h
  have : NeZero (j/2) := ⟨by omega⟩
  have hu := near_even a (j/2)
  rw [show 2*(j/2) = j by omega] at hu
  exact hu

theorem remainder (a : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ u : Scenario a, N ≤ u.n →
    |logGap u.m u.F u.γ u.p u.t - logBias u.m u.Q u.x| ≤ ε ∧
    |errGap u.m u.F u.γ u.p u.t -
      snr u.γ u.p u.t * deriv (xOf u.γ u.p) (snr u.γ u.p u.t) *
        deriv (logBias u.m u.Q) u.x| ≤ ε := by
  obtain ⟨N,hN⟩ := propagation (match_coefficients a) he
  refine ⟨N,?_⟩
  intro u hu
  rw [u.box.x_deriv.deriv,mul_div_cancel₀ _ u.box.rate.ne']
  exact estimate u.box u.etf.1 u.law u.phases (hN u hu)


end Bias

end ManovaMoments
