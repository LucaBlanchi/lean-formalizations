module

public import Proofs.Blocks

@[expose] public noncomputable section

namespace LampKernel.System

open scoped ComplexInnerProductSpace Topology
open Classical Filter Finset

variable {G : Type} [Group G] (s : System G)
variable {n m i j : ℕ} {u v : Space G}

def chunk (n : ℕ) (u : Space G) := ∑ i ∈ range (n+1), s.block n i u
def partialBlocks (N : ℕ) (u : Space G) := ∑ n ∈ range N, s.chunk n u

theorem inner_partial (hv : s.At n i v) (hi : i ≤ n) {N : ℕ} (hn : n < N) (x : Space G) :
    ⟪v,s.partialBlocks N x⟫ = ⟪v,x⟫ := by
  rw [partialBlocks, inner_sum, sum_eq_single_of_mem n (mem_range.mpr hn)]
  · rw [chunk, inner_sum, sum_eq_single_of_mem i (mem_range.mpr (by omega))]
    · exact s.inner_block hv x
    · intro j hj hji
      exact s.at_orth hv (s.at_block n j x) hi (Nat.le_of_lt_succ (mem_range.mp hj)) (.inr hji.symm)
  · intro m _ hmn
    rw [chunk, inner_sum]
    exact sum_eq_zero fun j hj => s.at_orth hv (s.at_block m j x) hi
      (Nat.le_of_lt_succ (mem_range.mp hj)) (.inl hmn.symm)

theorem inner_partial_sub (x : Space G) (N : ℕ) :
    ⟪s.partialBlocks N x, s.partialBlocks N x - x⟫ = 0 := by
  unfold partialBlocks
  rw [sum_inner]
  refine sum_eq_zero fun n hn => ?_
  unfold chunk
  rw [sum_inner]
  refine sum_eq_zero fun i hi => ?_
  rw [inner_sub_right]
  exact sub_eq_zero.mpr (s.inner_partial (s.at_block n i x)
    (Nat.le_of_lt_succ (mem_range.mp hi)) (mem_range.mp hn) x)

theorem weight_series : HasSum (fun n : ℕ => ((n : ℂ)+1) * weight n) 1 := by
  have hr : ‖(2 : ℂ)⁻¹‖ < 1 := by norm_num
  have h := ((hasSum_coe_mul_geometric_of_norm_lt_one hr).add
    (hasSum_geometric_of_norm_lt_one hr)).mul_right ((2 : ℂ)⁻¹ ^ 2)
  convert h using 1
  · funext n
    rw [weight, pow_add]
    ring
  · norm_num

theorem partial_delta (g : G) (N : ℕ) : ⟪delta g,s.partialBlocks N (delta g)⟫ =
    ∑ n ∈ range N, ((n : ℂ)+1) * weight n := by
  simp [partialBlocks, chunk, inner_sum, s.block_delta]

theorem partial_error (g : G) (N : ℕ) :
    ⟪s.partialBlocks N (delta g) - delta g, s.partialBlocks N (delta g) - delta g⟫ =
      1 - ∑ n ∈ range N, ((n : ℂ)+1) * weight n := by
  rw [inner_sub_left, s.inner_partial_sub, inner_sub_right, s.partial_delta,
    delta_inner, delta_apply, ite_eq_left rfl, zero_sub, neg_sub]

/-- Every point mass is a norm limit of finite sums of its block projections. -/
theorem tendsto_partial (g : G) :
    Tendsto (fun N => s.partialBlocks N (delta g)) atTop (𝓝 (delta g)) := by
  have h := (tendsto_const_nhds (x := (1 : ℂ))).sub weight_series.tendsto_sum_nat
  simp only [← s.partial_error g, sub_self] at h
  have hr := (Complex.continuous_re.continuousAt.tendsto.comp h).sqrt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Function.comp_def, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow,
    Real.sqrt_sq (norm_nonneg _)] using hr

theorem zero_of_slices (h : ∀ n i, i ≤ n → s.slice n v i = 0) : v = 0 := by
  ext g
  have H (N : ℕ) : ⟪s.partialBlocks N (delta g),v⟫ = 0 := by
    rw [partialBlocks, sum_inner]
    refine sum_eq_zero fun n _ => ?_
    rw [chunk, sum_inner]
    refine sum_eq_zero fun i hi => ?_
    rw [← s.inner_block (s.at_block n i (delta g)) v]
    have eq : s.block n i v = 0 := by
      rw [block, h n i (Nat.le_of_lt_succ (mem_range.mp hi)), map_zero]
    rw [eq, inner_zero_right]
  have h' := (s.tendsto_partial g).inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))
  simp only [H, delta_inner] at h'
  exact tendsto_nhds_unique h' tendsto_const_nhds

end LampKernel.System
