module

public import Proofs.FlowCost
public import Proofs.FlowEntry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Flow
open Filter Topology Bias
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P A : Mat ι} {γ p s C K R a : ℝ} {e u z t : ℂ} {b : Bits ι}

def close (C x y : ℝ) := x ≤ C*y ∧ y ≤ C*x

theorem close.zero (C : ℝ) : close C 0 0 := by simp [close]

theorem close.sum {J : Type} [Fintype J] {x y : J → ℝ}
    (h : ∀ i, close C (x i) (y i)) :
    close C (∑ i, x i) (∑ i, y i) := by
  rw [close,mul_sum,mul_sum]
  exact ⟨sum_le_sum fun i _ => (h i).1,sum_le_sum fun i _ => (h i).2⟩

theorem close.avg {x y : Bits ι → ℝ} (hp : Density p)
    (h : ∀ i, close C (x i) (y i)) :
    close C (E p x) (E p y) := by
  rw [close,←E_mul,←E_mul]
  exact ⟨E_mono hp fun i => (h i).1,E_mono hp fun i => (h i).2⟩

namespace Safe
variable (h : Safe C γ p u e z) (hf : Projection P) (hu : IsUnit (base P u b))
    (hk : IsUnit (kernel P γ p z b))
include h hf hu hk

theorem variance_close :
    close (C^24) (variance (M P γ p z b) 0 b) (variance (Y P u b) e b) := by
  unfold variance
  refine close.sum fun i => ?_
  cases hi : b i
  · simp only [Bool.false_eq_true,ite_false,sub_zero]
    have hh := h.tau_size.controls (mul_pos h.pos h.pos) 2 (h.absent hf hu hk hi)
    have h1 : (C*C)^2 ≤ C^24 := by
      rw [←sq,←pow_mul]
      exact pow_le_pow_right₀ h.one (by decide)
    exact ⟨hh.1.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)),
      hh.2.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))⟩
  exact close.zero _

theorem fourth_close :
    close (C^24) (offFourth (M P γ p z b)) (offFourth (Y P u b)) := by
  unfold offFourth
  refine close.sum fun i => close.sum fun j => ?_
  by_cases hi : i=j
  · simp only [hi,ite_true];exact close.zero _
  simp only [hi,ite_false]
  have hc := h.pos
  have hh := (h.total_size (b i) (b j)).controls (by positivity) 4 (h.distinct hf hu hk hi)
  rw [←pow_mul] at hh
  exact hh

end Safe

end Flow

end ManovaMoments
