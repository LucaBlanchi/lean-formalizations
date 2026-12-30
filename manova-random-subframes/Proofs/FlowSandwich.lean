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
include h hf hu hpa ha

theorem upper :
    E p (fun b => loss (Y P u b) e b) ≤ constant C a * reference P γ := by
  have hq := hpa.trans_lt ha
  have hh := initial_comparison hf ⟨h.aspect.le,h.aspect'.le⟩
  have hc := h.pos
  have hfa : 0 < factor C a := Real.exp_pos _
  have hp := (factor_one h.density.1 hq C)
  have he := reference_nonneg P γ
  have hw := (budget_bounds C ha).1
  refine (h.related hf hq hu).2.trans ?_
  calc
    _ ≤ C^24 * E p (fun b => Bias.cost (M P γ p z b)) :=
      mul_le_mul_of_nonneg_left (E_mono h.density fun b => loss_le _ _) (by positivity)
    _ ≤ C^24 * (factor C p * Bias.cost (off γ P)) :=
      mul_le_mul_of_nonneg_left (h.growth hf hq).1 (by positivity)
    _ ≤ C^24 * (factor C a * (budget C a * reference P γ)) := by
      have hh' := hh.2.trans (mul_le_mul_of_nonneg_right hw he)
      have := cost_nonneg (off γ P)
      gcongr; exact factor_le C h.density.1 hpa ha
    _ = _ := by unfold constant;ring

theorem lower :
    reference P γ ≤ constant C a * E p (fun b => loss (Y P u b) e b) := by
  have hq := hpa.trans_lt ha
  have hh := initial_comparison hf ⟨h.aspect.le,h.aspect'.le⟩
  have hc := h.pos
  have hfa : 0 < factor C a := Real.exp_pos _
  have hp := (factor_one h.density.1 hq C)
  have he := E_pos h.density (fun b => loss_nonneg (M P γ p z b) 0 b)
  have hw := (budget_bounds C ha).1
  have hv := overhead_one C hq
  have hG := h.end_good hf hq
  refine (hh.1.trans (h.growth hf hq).2).trans ?_
  calc
    _ ≤ factor C p * (overhead C p * E p (fun b => loss (M P γ p z b) 0 b)) :=
      mul_le_mul_of_nonneg_left (hG.recover h.density hq) (by linarith)
    _ ≤ factor C a * (budget C a * (C^24 * E p (fun b => loss (Y P u b) e b))) := by
      have := E_pos h.density (fun b => loss_nonneg (Y P u b) e b)
      gcongr
      · exact factor_le C h.density.1 hpa ha
      · exact overhead_le C hpa ha
      exact (h.related hf hq hu).1
    _ = _ := by unfold constant;ring

end Safe

end Flow

end ManovaMoments
