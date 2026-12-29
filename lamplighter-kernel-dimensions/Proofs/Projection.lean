module

public import Proofs.Trace

@[expose] public noncomputable section

namespace LampKernel.System

open scoped ComplexInnerProductSpace Topology
open Classical Filter Finset

variable {G : Type} [Group G] (s : System G)

theorem op_continuous : Continuous s.op := by
  have Pcont (i : ℤ) : Continuous (s.P i) := by
    exact continuous_const.smul (continuous_id.add (reg_cont (s.l i)))
  have Qcont (i : ℤ) : Continuous (s.Q i) := by
    exact continuous_const.smul (continuous_id.sub (reg_cont (s.l i)))
  have Bcont : Continuous s.B := by
    exact continuous_const.smul ((reg_cont (s.a 0)).sub
      ((reg_cont s.c).comp (reg_cont (s.a 0))))
  exact ((((Pcont 0).comp (reg_cont (s.t 1))).sub
    ((reg_cont (s.t (-1))).comp (Pcont 0))).sub
      ((Qcont (-1)).comp Bcont)).add ((Qcont 0).comp (reg_cont (s.a 2)))

theorem projection_exists :
    ∃ v : Space G, s.op v = 0 ∧ ∀ w, s.op w = 0 → ⟪w,v⟫ = ⟪w,delta 1⟫ := by
  let K := LinearMap.ker s.op
  let : IsClosed (K : Set (Space G)) :=
    (show Space G →L[ℂ] Space G from ⟨s.op, s.op_continuous⟩).isClosed_ker
  let : CompleteSpace K := IsClosed.completeSpace_coe
  refine ⟨K.starProjection (delta 1), K.starProjection_apply_mem _, ?_⟩
  intro w hw
  have h := (K.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal (delta 1)) w hw
  rw [inner_sub_right] at h
  exact (sub_eq_zero.mp h).symm

theorem projection_trace {x : ℂ}
    (h : Tendsto (fun N => ∑ n ∈ range N, s.contribution n) atTop (𝓝 x)) :
    ∃ v : Space G, s.op v = 0 ∧ (∀ w, s.op w = 0 → ⟪w,v⟫ = ⟪w,delta 1⟫) ∧ v 1 = x := by
  obtain ⟨v,hv,hp⟩ := s.projection_exists
  exact ⟨v,hv,hp,tendsto_nhds_unique (s.trace_limit hv hp) h⟩

end LampKernel.System
