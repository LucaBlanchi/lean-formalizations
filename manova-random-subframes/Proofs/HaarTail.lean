module

public import Proofs.HaarMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Haar
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : Submodule ℝ E} {x y z u v : E} {a b c d t r s L γ p η : ℝ}

def cap (A : Submodule ℝ E) (x : E) (d : ℝ) :=
  {T : Rot E | d < energy A (act T x)}

theorem cap_meas (A : Submodule ℝ E) (x : E) (d : ℝ) : MeasurableSet (cap A x d) :=
  (isOpen_lt continuous_const (energy_cont A x)).measurableSet

theorem cap_bound (A : Submodule ℝ E) (hx : ‖x‖=1) {l : ℕ}
    (hn : 0 < (finrank ℝ E:ℝ)) (hd : 0 < d) (hd' : d ≤ 1) (hη : 0 ≤ η) (he : η < 1)
    (h : (finrank ℝ A:ℝ)+2*l ≤ (d-η)*finrank ℝ E) :
    mass (cap A x d) ≤ (1-η)^l := by
  have hh := moment_bound A hx hn hd hd' hη he h
  rw [mul_pow] at hh
  apply le_of_mul_le_mul_right _ (pow_pos hd l)
  unfold mass
  rw [←integral_mul_const]
  refine le_trans (integral_mono ((integrable_weight _ (cap_meas ..)).mul_const _)
    (integrable ((energy_cont A x).pow l)) ?_) hh
  intro T
  change weight (cap A x d) T * d^l ≤ energy A (act T x)^l
  rw [weight,Set.indicator]
  split
  · rw [one_mul]; exact pow_le_pow_left₀ hd.le (show d < energy A (act T x) by assumption).le _
  rw [zero_mul];unfold energy;positivity

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]

theorem reduce_mass {S : Set (Rot E)} (hS : MeasurableSet S) (R : Rot D → Rot E)
    (hR : Continuous R) {K : ℝ} (hk : 0 ≤ K) (A : Submodule ℝ E) (x : E) (d : ℝ)
    (h : ∀ T, energy A (act T x) ≤ d → (∫ U, weight S (T*R U) ∂law D) ≤ K) :
    mass S ≤ mass (cap A x d) + K := by
  rw [mass_average hS R hR]
  have hw := integrable_weight _ (cap_meas A x d)
  have he : (∫ T, weight (cap A x d) T + K ∂law E) = mass (cap A x d)+K := by
    rw [integral_add hw (integrable_const _)];simp [mass]
  rw [←he]
  refine integral_mono_of_nonneg ?_ (hw.add (integrable_const _)) (Eventually.of_forall ?_)
  · exact Eventually.of_forall fun T => integral_nonneg fun U => by
      rw [weight,Set.indicator];split <;> norm_num
  intro T
  change (∫ U, weight S (T*R U) ∂law D) ≤ weight (cap A x d) T + K
  by_cases hh : T ∈ cap A x d
  · rw [weight,Set.indicator_of_mem hh]
    have hm : MeasurableSet {U | T*R U ∈ S} := (continuous_const.mul hR).measurable hS
    exact (mass_bound hm).trans (le_add_of_nonneg_right hk)
  rw [weight,Set.indicator_of_notMem hh,zero_add]
  exact h T (le_of_not_gt hh)

end Haar

end ManovaMoments
