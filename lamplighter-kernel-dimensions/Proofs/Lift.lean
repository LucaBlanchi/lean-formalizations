module

public import Proofs.Resolution

@[expose] public noncomputable section

namespace LampKernel.System

open scoped ComplexInnerProductSpace
open Classical Finset

variable {G : Type} [Group G] (s : System G)
variable {n m i j : ℕ} {u v : Space G}

theorem apow (i : ℕ) (u : Space G) : (s.A 0 ^ i) u = reg (s.a 0 ^ i) u :=
  reg_pow _ _ _

theorem papow (n i : ℕ) (u : Space G) :
    s.p n ((s.A 0 ^ i) u) = (s.A 0 ^ i) (s.p n u) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Module.End.mul_apply, s.pA, ih, Module.End.mul_apply]

theorem apow_adj (i : ℕ) (u v : Space G) : ⟪(s.A 0 ^ i) u,v⟫ = ⟪u,(s.A 0 ^ i) v⟫ := by
  rw [s.apow, s.apow, reg_adj, ← inv_pow, inv_eq_of_mul_eq_one_left (s.aa _)]

theorem apow_inner (i : ℕ) (u v : Space G) :
    ⟪(s.A 0 ^ i) u,(s.A 0 ^ i) v⟫ = ⟪u,v⟫ := by
  rw [s.apow, s.apow, reg_inner]

theorem apow_matches (hu : s.Matches (pattern n) u) (i : ℕ) :
    s.Matches (pattern n) ((s.A 0 ^ i) u) := by
  have he : s.p n u = u := s.proj_fixed hu
  have e : s.p n ((s.A 0 ^ i) u) = (s.A 0 ^ i) u := by rw [s.papow,he]
  rw [← e]
  exact s.proj_matches _ _

def liftAt (i : ℕ) (u : Space G) := s.T (-(i : ℤ)) ((s.A 0 ^ i) u)

/-- Lift of admissible initial data. This version omits normalization by √(n+1). -/
def lift (n : ℕ) (u : Space G) := ∑ i ∈ range (n+1), s.liftAt i u

theorem at_lift (hu : s.Matches (pattern n) u) (i : ℕ) : s.At n i (s.liftAt i u) := by
  rw [At, liftAt, s.T_add, add_neg_cancel, s.T_zero]
  exact s.apow_matches hu _

theorem slice_lift (hu : s.Matches (pattern n) u) (hi : i ≤ m) :
    s.slice m (s.lift n u) i = if m = n then (s.A 0 ^ i) u else 0 := by
  rw [slice, lift, map_sum, map_sum]
  by_cases h : m = n
  · subst m
    rw [ite_eq_left rfl, sum_eq_single_of_mem i (mem_range.mpr (by omega))]
    · rw [liftAt, s.T_add, add_neg_cancel, s.T_zero]
      exact s.proj_fixed (s.apow_matches hu i)
    · intro j hj hji
      exact s.slice_zero (s.at_lift hu j) hi (Nat.le_of_lt_succ (mem_range.mp hj)) (.inr hji.symm)
  · rw [ite_eq_right h]
    exact sum_eq_zero fun j hj => s.slice_zero (s.at_lift hu j) hi
      (Nat.le_of_lt_succ (mem_range.mp hj)) (.inl h)

theorem slice_lift_prev (hu : s.Matches (pattern n) u) (hi : i ≤ m) :
    (s.ends m).prev (s.slice m (s.lift n u)) i =
      if m = n then (s.ends m).prev (fun j => (s.A 0 ^ j) u) i else 0 := by
  simp only [Ends.prev, s.slice_lift hu (Nat.zero_le m), s.slice_lift hu (show i-1 ≤ m by omega)]
  by_cases h : m = n <;> simp [h, Ends.B]

theorem lift_kernel (hu : s.Matches (pattern n) u) (ha : (s.ends n).Admits u) :
    s.op (s.lift n u) = 0 := by
  apply s.zero_of_slices
  intro m i hi
  rw [s.projected_equation _ _ _ hi, s.slice_lift_prev hu hi, s.slice_lift hu hi]
  have hs : (s.ends n).Solves n (fun j => (s.A 0 ^ j) u) := (s.ends n).converse ha n
  by_cases h : i < m
  · rw [ite_eq_left h, ite_eq_left h, s.slice_lift hu h, add_zero]
    by_cases hmn : m = n
    · subst m
      exact sub_eq_zero.mpr (by simpa using hs.1 i h)
    · simp [hmn]
  · have h' : i = m := by omega
    subst i
    rw [ite_eq_right h, ite_eq_right h, zero_sub, neg_add_eq_sub]
    by_cases hmn : m = n
    · subst m
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact sub_eq_zero.mpr hs.2
    · simp [hmn]

end LampKernel.System
