module

public import Matrices.AdelicAdditiveLevel

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace Set Filter
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

theorem finiteLevel_nhds {s : Set (FiniteAdd K)} (hs : s ∈ 𝓝 0) :
    ∃ m : ℕ+, (finiteLevel K m : Set (FiniteAdd K)) ⊆ s := by
  obtain ⟨U,hU,ho,h0⟩ := mem_nhds_iff.mp hs
  have hc := (additiveIntegralMap_compact (𝓞 K) K).diff ho
  obtain ⟨m,hm⟩ := hc.elim_directed_family_closed (fun m => (finiteLevel K m : Set (FiniteAdd K)))
    (fun m => (finiteLevel_compact K m).isClosed)
    (Set.disjoint_left.mpr fun x hx ht => hx.2 ((finiteLevel_zero (mem_iInter.mp ht)).symm ▸ h0))
    (fun m n => ⟨m*n,finiteLevel_mul_le m n,by rw [mul_comm];exact finiteLevel_mul_le n m⟩)
  exact ⟨m, fun x hx => hU (by_contra fun hu =>
    Set.disjoint_left.mp hm ⟨finiteLevel_le m hx,hu⟩ hx)⟩

theorem finiteLevel_approx (x : FiniteAdd K) (m : ℕ+) :
    ∃ a : K, x - algebraMap K (FiniteAdd K) a ∈ finiteLevel K m := by
  obtain ⟨b,hb⟩ := additive_finite_approx (algebraMap K (FiniteAdd K) (m.val : K)⁻¹ * x)
  refine ⟨m.val * b,?_⟩
  have hn : (m.val : K) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
  change _ ∈ (finiteLevel K m : Set (FiniteAdd K))
  rw [finiteLevel_eq,Set.mem_preimage,mul_sub,← map_mul,inv_mul_cancel_left₀ hn]
  exact hb

theorem finiteLevel_diagonal (a : K) (m : ℕ+) :
    algebraMap K (FiniteAdd K) a ∈ finiteLevel K m ↔
      (m.val : K)⁻¹ * a ∈ (algebraMap (𝓞 K) K).range := by
  change _ ∈ (finiteLevel K m : Set (FiniteAdd K)) ↔ _
  rw [finiteLevel_eq,Set.mem_preimage,← map_mul]
  exact additive_diagonal_integral _

theorem finiteLevel_dense (K : Type*) [Field K] [NumberField K] :
    DenseRange (algebraMap K (FiniteAdd K)) := by
  intro x
  apply mem_closure_iff_nhds.mpr
  intro s hs
  obtain ⟨m,hm⟩ := finiteLevel_nhds (show (fun y => x-y) ⁻¹' s ∈ 𝓝 0 from
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (by simpa using hs))
  obtain ⟨a,ha⟩ := finiteLevel_approx x m
  exact ⟨_,by simpa using hm ha,a,rfl⟩

end
end Matrices
