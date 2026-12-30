module

public import Proofs.FlowChange
public import Proofs.EnergyFloor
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

def variance (A : Mat ι) (e : ℂ) (b : Bits ι) :=
  ∑ i, if b i then 0 else ‖A i i-e‖^2

omit [DecidableEq ι] in
theorem variance_pos (A : Mat ι) (e : ℂ) (b : Bits ι) : 0 ≤ variance A e b :=
  sum_nonneg fun _ _ => by split; exact le_rfl;exact sq_nonneg _

omit [DecidableEq ι] in
theorem variance_zero (A : Mat ι) (b : Bits ι) : variance A 0 b ≤ diagEnergy A := by
  simp only [variance,sub_zero,diagEnergy]
  exact sum_le_sum fun _ _ => by split; exact sq_nonneg _;exact le_rfl

theorem fourth (A : Mat ι) : offFourth A ≤ energy A :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split;positivity;exact le_rfl

theorem upper_cost (h : ‖A‖ ≤ C) :
    Bias.cost A ≤ (1+C^2)*diagEnergy A + offFourth A := by
  rw [Bias.cost,add_mul,one_mul,add_assoc]
  apply add_le_add le_rfl
  unfold energy diagEnergy offFourth
  rw [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [←sub_le_iff_le_add,←sum_sub_distrib,sum_eq_single i]
  · simp only [ite_true,sub_zero,show (4:ℕ)=2*2 by rfl,pow_mul,sq (‖A i i‖^2)]
    gcongr; exact (entry _ _ _).trans h
  · intro j _ hj
    simp [Ne.symm hj]
  simp

theorem initial_cost (P : Mat ι) (γ : ℝ) :
    diagEnergy (off γ P) = diagCost P γ ∧ offFourth (off γ P) = offFourth P := by
  refine ⟨by simp [off,diagEnergy,diagCost],?_⟩
  apply sum_congr rfl
  intro i _
  refine sum_congr rfl fun j _ => ?_
  by_cases he : i=j <;> simp [he,off,one_apply]

def reference (P : Mat ι) (γ : ℝ) := diagCost P γ + offFourth P

theorem reference_nonneg (P : Mat ι) (γ : ℝ) : 0 ≤ reference P γ :=
  add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (offFourth_pos _)

theorem initial_comparison (h : Projection P) (hg : Density γ) :
    reference P γ ≤ Bias.cost (off γ P) ∧ Bias.cost (off γ P) ≤ 2*reference P γ := by
  rw [Bias.cost,(initial_cost P γ).1]
  have hh := fourth (off γ P)
  rw [(initial_cost P γ).2] at hh
  exact ⟨add_le_add le_rfl hh,by unfold reference;linarith [h.energy_shift hg,offFourth_pos P]⟩

end Flow

end ManovaMoments
