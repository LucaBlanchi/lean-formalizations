module

public import Proofs.Reference
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace ManovaMoments
open PowerSeries Finset

/-- Characterization of the centered moment sequence by the power series
equation in §1 (with X = -u). -/
def IsMANOVA (γ p : ℝ) (a : ℕ → ℂ) : Prop :=
  let w := C (γ:ℂ) * (PowerSeries.mk (uncenter p a) - 1)
  constantCoeff w = 0 ∧ w*(1+w) = X*(C (γ:ℂ)+w)*(C (p:ℂ)+w)

theorem uncenter_inj (p : ℝ) {a b : ℕ → ℂ}
    (h : PowerSeries.mk (uncenter p a) = PowerSeries.mk (uncenter p b)) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := congrArg (coeff n) h
    rw [coeff_mk,coeff_mk,uncenter,uncenter,sum_range_succ',sum_range_succ'] at he
    have hs : ∑ k ∈ range n, (n.choose (k+1):ℂ) * (p:ℂ)^(k+1)*a (n-(k+1)) =
        ∑ k ∈ range n, (n.choose (k+1):ℂ) * (p:ℂ)^(k+1)*b (n-(k+1)) := by
      exact sum_congr rfl fun k hk => by
        have := mem_range.mp hk
        rw [ih (n-(k+1)) (by omega)]
    rw [hs] at he
    simpa using add_left_cancel he

theorem quadratic_unique (g p v w : ℂ⟦X⟧)
    (hv : constantCoeff v = 0 ∧ v*(1+v) = X*(g+v)*(p+v))
    (hw : constantCoeff w = 0 ∧ w*(1+w) = X*(g+w)*(p+w)) : v = w := by
  have he : IsUnit (1+v+w-X*(g+p+v+w)) := by
    rw [isUnit_iff_constantCoeff]
    simp [hv.1,hw.1]
  apply he.mul_right_cancel
  linear_combination hv.2 - hw.2

theorem unique_law {γ p : ℝ} (hg : 0 < γ) {a : ℕ → ℂ} (ha : IsMANOVA γ p a) :
    a = fun r => jacobi γ p r 0 := by
  have hu : IsUnit (C (γ:ℂ) : ℂ⟦X⟧) := by
    rw [isUnit_iff_constantCoeff,constantCoeff_C,isUnit_iff_ne_zero]
    exact_mod_cast hg.ne'
  exact uncenter_inj p (sub_left_inj.mp (hu.mul_left_cancel
    (quadratic_unique _ _ _ _ ha (reference_quadratic γ p))))

end ManovaMoments
