module

public import Proofs.FlowDiskRoot
public import Proofs.FlowMain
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

theorem roots (γ p : ℝ) (hg : 0 ≤ γ ∧ γ ≤ 1) (hp : 0 ≤ p) (hq : p < 1) :
    (∀ v : ℝ, 0 ≤ v → ∃! y : ℝ, y ∈ Set.Icc (0:ℝ) 1 ∧ Law γ p v y) ∧
    ∃ f : ℂ → ℂ, f 0 = γ ∧ ∀ u : ℂ, ‖u‖≤1/32 →
      AnalyticAt ℂ f u ∧ ‖f u‖ ≤ 2 ∧ Law γ p u (f u) ∧
      ∀ e : ℂ, ‖e‖ ≤ 2 → Law γ p u e → e = f u := by
  have hp' : Density p := ⟨hp,hq.le⟩
  refine ⟨fun _ hv => real_root hg hp' hq hv,branch γ p,?_,?_⟩
  · have hh := branch_law hg hp' (u:=0) (by norm_num)
    simpa [Law] using hh.symm
  intro u hu
  have he := branch_le hg hp' hu
  have hl := branch_law hg hp' hu
  exact ⟨analytic_branch hg hp' hu,he,hl,fun _ ht hr => uniqueness hg hp' hu ht he hr hl⟩

end Flow

end ManovaMoments
