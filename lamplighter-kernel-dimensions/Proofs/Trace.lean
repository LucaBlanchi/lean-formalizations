module

public import Proofs.Diagonal

@[expose] public noncomputable section

namespace LampKernel.System

open scoped ComplexInnerProductSpace Topology
open Classical Filter Finset

variable {G : Type} [Group G] (s : System G)
variable {n m i j : ℕ} {u v : Space G}

theorem pt_delta (i : ℕ) : (s.A 0 ^ i) (s.T i (delta 1)) = delta (s.pt i) := by
  rw [s.apow, T, reg_delta, mul_one, reg_delta, pt]

theorem lift_inner_delta (hi : i ≤ n) :
    ⟪s.lift n (s.q n (delta (s.pt i))),delta 1⟫ = s.contribution n := by
  rw [lift, sum_inner, sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · rw [liftAt, s.T_adj, neg_neg, s.apow_adj, s.pt_delta, inner_delta, s.q_diagonal]
    unfold contribution weight; split <;> simp [map_ofNat]
  · intro j _ hji
    rw [liftAt, s.T_adj, neg_neg, s.apow_adj, s.pt_delta, inner_delta, s.q_offdiag _ hji.symm,
      map_zero]

theorem lift_inner_kernel (hu : s.Matches (pattern n) u) (hv : s.op v = 0) :
    ⟪s.lift n u,v⟫ = ((n : ℂ) + 1) * ⟪u,s.slice n v 0⟫ := by
  have he (j : ℕ) (hj : j ≤ n) :
      ⟪s.liftAt j u,v⟫ = ⟪u,s.slice n v 0⟫ := by
    rw [liftAt, s.T_adj, neg_neg, ← s.proj_inner' (s.apow_matches hu j)]
    change ⟪(s.A 0 ^ j) u,s.slice n v j⟫ = _
    rw [(s.ends n).recurrence (s.from_kernel hv n) j hj]
    exact s.apow_inner _ _ _
  rw [lift, sum_inner]
  rw [sum_congr rfl (fun j hj => he j (Nat.le_of_lt_succ (mem_range.mp hj)))]
  simp

theorem block_inner_kernel (hv : s.op v = 0) (hi : i ≤ n) :
    ⟪s.block n i (delta 1),v⟫ = ⟪s.q n (delta (s.pt i)),s.slice n v 0⟫ := by
  have hs := s.from_kernel hv n
  rw [s.q_inner (show s.Matches (pattern n) (s.slice n v 0) from s.proj_matches _ _)
    ((s.ends n).initial hs), ← s.pt_delta, s.apow_adj]
  have h : (s.A 0 ^ i) (s.slice n v 0) = s.slice n v i :=
    ((s.ends n).recurrence hs i hi).symm
  rw [h, block, s.T_adj, neg_neg, slice, slice]
  have m1 := s.proj_matches (pattern n) (s.T i (delta 1))
  have m2 := s.proj_matches (pattern n) (s.T i v)
  exact (s.proj_inner' m1 _).symm.trans (s.proj_inner m2 _)

theorem block_trace (hv : s.op v = 0)
    (hp : ∀ w, s.op w = 0 → ⟪w,v⟫ = ⟪w,delta 1⟫) (hi : i ≤ n) :
    ((n : ℂ)+1) * ⟪s.block n i (delta 1),v⟫ = s.contribution n := by
  rw [s.block_inner_kernel hv hi, ← s.lift_inner_kernel (s.q_matches n _) hv,
    hp _ (s.lift_kernel (s.q_matches n _) (s.q_admits n _)), s.lift_inner_delta hi]

theorem chunk_trace (hv : s.op v = 0)
    (hp : ∀ w, s.op w = 0 → ⟪w,v⟫ = ⟪w,delta 1⟫) (n : ℕ) :
    ⟪s.chunk n (delta 1),v⟫ = s.contribution n := by
  have h : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  apply mul_left_cancel₀ h
  rw [chunk, sum_inner, mul_sum, sum_congr rfl (fun i hi =>
    s.block_trace hv hp (Nat.le_of_lt_succ (mem_range.mp hi)))]
  simp

theorem trace_limit (hv : s.op v = 0)
    (hp : ∀ w, s.op w = 0 → ⟪w,v⟫ = ⟪w,delta 1⟫) :
    Tendsto (fun N => ∑ n ∈ range N, s.contribution n) atTop (𝓝 (v 1)) := by
  have h := (s.tendsto_partial 1).inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))
  simpa only [partialBlocks, sum_inner, s.chunk_trace hv hp, delta_inner] using h

end LampKernel.System
