module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section


namespace Matrices
open Metric

variable {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L]

theorem finite_lattice_ball (R : ℝ) :
    {x : E | x ∈ L ∧ ‖x‖ ≤ R}.Finite := by
  have hc : IsClosed (L : Set E) := L.toAddSubgroup.isClosed_of_discreteTopology
  have hd : IsDiscrete (L : Set E) := by rw [SetLike.isDiscrete_iff_discreteTopology]; infer_instance
  have hf := ((isCompact_closedBall (0:E) R).inter_left hc).finite
    (hd.mono Set.inter_subset_left)
  simpa [Set.inter_def,Metric.mem_closedBall] using hf

theorem shortest_outside (S : Set E) (h : ∃ x ∈ L, x ∉ S) :
    ∃ x ∈ L, x ∉ S ∧ ∀ y ∈ L, y ∉ S → ‖x‖ ≤ ‖y‖ := by
  obtain ⟨z,hz,hzs⟩ := h
  let D := {x : E | x ∈ L ∧ ‖x‖ ≤ ‖z‖} \ S
  have hd : D.Finite := (finite_lattice_ball L ‖z‖).sdiff
  obtain ⟨x,⟨⟨hx,hxz⟩,hxs⟩,hm⟩ :=
    Set.exists_min_image D (fun v => ‖v‖) hd ⟨z,⟨hz,le_rfl⟩,hzs⟩
  refine ⟨x,hx,hxs,fun y hy hys => ?_⟩
  rcases le_total ‖y‖ ‖z‖ with le|le
  · exact hm y ⟨⟨hy,le⟩,hys⟩
  · exact hxz.trans le

end Matrices
