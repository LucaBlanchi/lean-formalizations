module

public import Proofs.FlowConstant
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

namespace Safe
variable (h : Safe C γ p u e z) (hf : Projection P) (hu : ∀ b, IsUnit (base P u b))
    (hpa : p ≤ a) (ha : a<1)

include h hf hpa ha in
theorem diag_budget :
    diagCost P γ + (p*fine C p z)*Bias.cost (off γ P) ≤
      budget C a*(diagCost P γ + p*‖u‖^2 * reference P γ) := by
  have hh := initial_comparison hf ⟨h.aspect.le,h.aspect'.le⟩
  have hp := h.density.1
  have hw := (budget_bounds C ha).1
  have he := reference_nonneg P γ
  have hf' := fine_nonneg C (hpa.trans_lt ha) z
  rw [mul_add]
  refine add_le_add (le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) (by linarith)) ?_
  calc
    _ ≤ (p*fine C p z)*(2*reference P γ) :=
      mul_le_mul_of_nonneg_left hh.2 (by positivity)
    _ = p*(2*fine C p z)*reference P γ := by ring
    _ ≤ p*(budget C a*‖u‖^2)*reference P γ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.fine_le hpa ha) hp) he
    _ = _ := by ring

include h hf hu hpa ha in
theorem diagonal :
    E p (fun b => variance (Y P u b) e b) ≤
      constant C a * (diagCost P γ + p*‖u‖^2 * reference P γ) := by
  have hq := hpa.trans_lt ha
  have hp := h.density.1
  have hG := h.end_good hf hq
  have hh := close.avg h.density (fun b => h.variance_close hf (hu b) (hG.unit b))
  have hd := (E_mono h.density (fun b => variance_zero (M P γ p z b) b)).trans
    (h.sharp_bound hf hq)
  have he := reference_nonneg P γ
  have hw := (budget_bounds C ha).1
  have hv : 0 ≤ diagCost P γ := sum_nonneg fun _ _ => sq_nonneg _
  have := factor_one hp hq C
  have ht := fine_nonneg C hq z
  have := cost_nonneg (off γ P)
  refine hh.2.trans ((mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ C^24)).trans ?_)
  have hfa : 0 < factor C a := Real.exp_pos _
  rw [constant,mul_assoc (C^24*factor C a),mul_assoc (C^24) (factor C a)]
  gcongr C^24 * (?_ * ?_)
  · exact factor_le C hp hpa ha
  exact h.diag_budget hf hpa ha

end Safe

end Flow

end ManovaMoments
