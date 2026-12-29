module

public import Proofs.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Separating doublings from additions. -/
@[expose] public section
namespace ChainLengths

variable {a : ℕ → ℕ} {n i j k l r N s h : ℕ}

theorem Chain.size (ha : Chain a r) (hi : i ≤ r) : a i ≤ 2^i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [ha.1]
    | succ i =>
      obtain ⟨j,hj,k,hk,e⟩ := ha.2 i hi
      have aux (l : ℕ) (hl : l ≤ i) :=
        (ih l (by omega) (by omega)).trans (Nat.pow_le_pow_right (by decide) hl)
      rw [e,pow_succ,mul_two]
      exact Nat.add_le_add (aux _ hj) (aux _ hk)

theorem shift_lower (hn : 2^N ≤ n) (h : ℕ) : N+h ≤ length (2^h*n) := by
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  obtain ⟨a,ha,he⟩ := minimal (show 0 < 2^h*n by positivity)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add,mul_comm]
  exact (Nat.mul_le_mul_left _ hn).trans (he.ge.trans (ha.size le_rfl))

theorem stable_witness (n : ℕ) :
    ∃ h : ℕ, length (2^h*n) - h = stableLength n :=
  Nat.sInf_mem (Set.range_nonempty _)

structure Valid (a : ℕ → ℕ) (r : ℕ) : Prop where
  chain : Chain a r
  inc : ∀ i < r, a i < a (i+1)

theorem Valid.mono (h : Valid a r) (hi : i ≤ j) (hj : j ≤ r) : a i ≤ a j := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.inc j hj).le

theorem Valid.le_double (h : Valid a r) (hi : i < r) : a (i+1) ≤ 2*a i := by
  obtain ⟨j,hj,k,hk,e⟩ := h.chain.2 i hi
  rw [e,two_mul]
  exact Nat.add_le_add (h.mono hj hi.le) (h.mono hk hi.le)

theorem Valid.small (h : Valid a r) (hi : i+1 < r) (ne : a (i+1+1) ≠ 2*a (i+1)) :
    a (i+1+1) ≤ 3*a i := by
  obtain ⟨j,hj,k,hk,e⟩ := h.chain.2 (i+1) hi
  have := h.le_double (show i < r by omega)
  have := h.mono hj hi.le
  have := h.mono hk hi.le
  by_cases hu : j ≤ i
  · have := h.mono hu (by omega : i ≤ r)
    omega
  by_cases hv : k ≤ i
  · have := h.mono hv (by omega : i ≤ r)
    omega
  rw [show j = i+1 by omega,show k = i+1 by omega] at e
  omega

def rank (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if a (i+1) = 2*a i then rank a i else rank a i+1

def tick (a : ℕ → ℕ) (i : ℕ) := i - rank a i

theorem rank_step (a : ℕ → ℕ) (i : ℕ) :
    rank a i ≤ rank a (i+1) ∧ rank a (i+1) ≤ rank a i + 1 := by
  rw [rank]; split <;> omega

theorem rank_mono (a : ℕ → ℕ) : Monotone (rank a) :=
  monotone_nat_of_le_succ (fun i => (rank_step a i).1)

theorem rank_index (a : ℕ → ℕ) (i : ℕ) : rank a i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (rank_step a i).2.trans (Nat.add_le_add_right ih _)

theorem tick_mono (a : ℕ → ℕ) : Monotone (tick a) := by
  apply monotone_nat_of_le_succ
  intro i
  have := rank_step a i
  unfold tick
  omega

theorem split_time (a : ℕ → ℕ) (i : ℕ) : rank a i + tick a i = i :=
  Nat.add_sub_of_le (rank_index _ _)

theorem Valid.bound (h : Valid a r) (hi : i ≤ r) :
    a i ^ 6 * 2^rank a i ≤ 2^(6*i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [h.chain.1,rank]
    | succ i =>
      rw [rank]
      split
      · rename_i e
        rw [e,mul_pow,show 6*(i+1) = 6+6*i by omega,pow_add,mul_assoc]
        exact Nat.mul_le_mul_left _ (ih _ (by omega : i < i+1) (by omega))
      rename_i ne
      cases i with
      | zero =>
        have := h.inc 0 hi
        have := h.le_double hi
        have := h.chain.1
        omega
      | succ i =>
        have hr := Nat.pow_le_pow_right (by decide : 0 < 2)
          (show rank a (i+1)+1 ≤ rank a i+2 by have := rank_step a i; omega)
        refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (h.small hi ne) 6) hr) ?_
        rw [mul_pow,pow_add,show 6*(i+1+1) = 6*i+12 by omega,pow_add]
        have := ih i (by omega) (by omega)
        nlinarith [Nat.zero_le (a i ^ 6 * 2^rank a i)]

theorem Valid.few (v : Valid a r) (ha : 2^(N+h) ≤ a r) (hr : r ≤ N+h+s) :
    rank a r ≤ 6*s := by
  have e := (Nat.mul_le_mul_right (2^rank a r) (Nat.pow_le_pow_left ha 6)).trans (v.bound le_rfl)
  rw [← pow_mul,← pow_add] at e
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e
  omega

end ChainLengths
