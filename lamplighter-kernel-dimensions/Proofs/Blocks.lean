module

public import Proofs.System

@[expose] public noncomputable section

namespace LampKernel.System

open scoped ComplexInnerProductSpace
open Classical

variable {G : Type} [Group G] (s : System G)
variable {n m i j : ℕ} {u v : Space G}

/-- x has the cut pattern of an interval of length n+1 with origin at i. -/
def At (n i : ℕ) (x : Space G) := s.Matches (pattern n) (s.T i x)

/-- Orthogonal projection onto At n i. -/
def block (n i : ℕ) (x : Space G) := s.T (-(i : ℤ)) (s.slice n x i)

theorem at_block (n i : ℕ) (x : Space G) : s.At n i (s.block n i x) := by
  rw [At, block, s.T_add, add_neg_cancel, s.T_zero]
  exact s.proj_matches _ _

theorem at_lamp (hu : s.At n i u) (k : ℤ) (b : Bool)
    (h : ((i : ℤ)+k,b) ∈ pattern n) : s.L k u = sign b • u := by
  have e : s.T i (s.L k u) = s.T i (sign b • u) := by
    rw [s.TL, map_smul]
    exact hu _ _ h
  have e' := congrArg (s.T (-(i : ℤ))) e
  simpa only [s.T_add, neg_add_cancel, s.T_zero] using e'

theorem at_orth_aux (hu : s.At n i u) (hv : s.At m j v)
    (hj : j ≤ m) (hlt : i < j ∨ i = j ∧ n < m) : ⟪u,v⟫ = 0 := by
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ,
      ((i : ℤ) + k, false) ∈ pattern n ∧ ((j : ℤ) + k, true) ∈ pattern m := by
    rcases hlt with h|⟨rfl,h⟩
    · exact ⟨-1-i, (mem_pattern ..).2 (.inl ⟨by omega,rfl⟩),
        (mem_pattern ..).2 (.inr (.inr ⟨by omega,by omega,rfl⟩))⟩
    · exact ⟨(n : ℤ)-i, (mem_pattern ..).2 (.inr (.inl ⟨by omega,rfl⟩)),
        (mem_pattern ..).2 (.inr (.inr ⟨by omega,by omega,rfl⟩))⟩
  have e : ⟪s.L k u,s.L k v⟫ = ⟪u,v⟫ := reg_inner _ _ _
  rw [s.at_lamp hu _ _ hk, s.at_lamp hv _ _ hk'] at e
  simp [sign] at e
  linear_combination -e / 2

theorem at_orth (hu : s.At n i u) (hv : s.At m j v) (hi : i ≤ n) (hj : j ≤ m)
    (hne : n ≠ m ∨ i ≠ j) : ⟪u,v⟫ = 0 := by
  by_cases h : i < j ∨ i = j ∧ n < m
  · exact s.at_orth_aux hu hv hj h
  · rw [← inner_conj_symm, s.at_orth_aux hv hu hi (by omega), map_zero]

theorem block_inner (hv : s.At n i v) (x : Space G) :
    ⟪s.block n i x,v⟫ = ⟪x,v⟫ := by
  rw [block, s.T_adj, neg_neg, slice]
  exact (s.proj_inner hv _).trans (reg_inner _ _ _)

theorem inner_block (hv : s.At n i v) (x : Space G) :
    ⟪v,s.block n i x⟫ = ⟪v,x⟫ := by
  rw [← inner_conj_symm, s.block_inner hv, inner_conj_symm]

theorem block_fixed (hv : s.At n i v) : s.block n i v = v := by
  rw [block, slice]
  have e : s.p n (s.T i v) = s.T i v := s.proj_fixed hv
  rw [e, s.T_add, neg_add_cancel, s.T_zero]

theorem slice_zero (hv : s.At m j v) (hi : i ≤ n) (hj : j ≤ m)
    (hne : n ≠ m ∨ i ≠ j) : s.slice n v i = 0 := by
  have h := s.at_orth (s.at_block n i v) hv hi hj hne
  rw [← s.inner_block (s.at_block n i v) v, inner_self_eq_zero] at h
  simpa only [block, s.T_add, add_neg_cancel, s.T_zero, map_zero] using congrArg (s.T i) h

def weight (n : ℕ) : ℂ := ((2 : ℂ)⁻¹)^(n+2)

theorem block_delta (n i : ℕ) (g : G) : ⟪delta g,s.block n i (delta g)⟫ = weight n := by
  rw [← inner_conj_symm, block, s.T_adj, neg_neg, slice]
  simp only [T, reg_delta, inner_delta, p, s.proj_diagonal (pattern_distinct n),
    starRingEnd_apply, star_star]
  simp [weight, pattern]

end LampKernel.System
