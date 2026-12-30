module

public import Proofs.FlowSharp
public import Proofs.FlowRecover
public import Proofs.FlowTransfer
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
variable (h : Safe C γ p u e z) (hf : Projection P) (hq : p < 1)
include h hf hq

theorem end_good : Good P γ p z C := by
  have hh := h.good hf hq (s:=p) ⟨h.density.1,le_rfl⟩
  rwa [time_end hq] at hh

theorem growth :
    close (factor C p) (E p (fun b => Bias.cost (M P γ p z b))) (Bias.cost (off γ P)) := by
  rcases h.density.1.eq_or_lt with he|hp
  · subst p
    rw [E_zero,initial hf (h.end_good hf hq)]
    simp [close,factor]
  have hh := packet_growth hp hq (fun _ hs => h.good hf hq hs)
  dsimp only [packet] at hh
  rw [initial hf (h.good hf hq ⟨le_rfl,hp.le⟩)] at hh
  exact hh

theorem sharp_bound :
    E p (fun b => diagEnergy (M P γ p z b)) ≤
      factor C p*(diagCost P γ + (p*fine C p z)*Bias.cost (off γ P)) := by
  rcases h.density.1.eq_or_lt with he|hp
  · subst p
    rw [E_zero,initial hf (h.end_good hf hq),(initial_cost P γ).1]
    simp [factor]
  have hh := sharp hp hq (fun _ hs => h.good hf hq hs)
  dsimp only at hh
  rwa [initial hf (h.good hf hq ⟨le_rfl,hp.le⟩),(initial_cost P γ).1] at hh

variable (hu : ∀ b, IsUnit (base P u b))
include hu

theorem related :
    close (C^24) (E p (fun b => loss (M P γ p z b) 0 b))
      (E p (fun b => loss (Y P u b) e b)) := by
  refine close.avg h.density fun b => ?_
  have hk := (h.end_good hf hq).unit b
  have hv := h.variance_close hf (hu b) hk
  have hw := h.fourth_close hf (hu b) hk
  rw [close,loss,loss,mul_add,mul_add]
  exact ⟨add_le_add hv.1 hw.1,add_le_add hv.2 hw.2⟩

end Safe

end Flow

end ManovaMoments
