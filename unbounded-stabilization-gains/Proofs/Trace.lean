module

public import Proofs.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A trace has B additions. Its clock counts only the intervening doublings. -/
@[expose] public section
namespace ChainLengths

structure Trace (B : ℕ) where
  x : ℕ → ℝ
  t : ℕ → ℕ
  u : ℕ → ℕ
  v : ℕ → ℕ
  q : ℕ → ℕ
  start : x 0 = 1
  zero : t 0 = 0
  mono : ∀ {i j : ℕ}, i ≤ j → j ≤ B → t i ≤ t j
  inc : ∀ i < B, x i < x (i+1)
  gate : ∀ i < B, Gate x t i (u i) (v i) (q i)

variable {a : ℕ → ℕ} {B n i j r N s h : ℕ}

theorem Valid.trace (h : Valid a r) :
    ∃ tr : Trace (rank a r), tr.x (rank a r) = relative a r := by
  have aux (i : ℕ) : ∃ u v q, i < rank a r → Gate (traceValue a) (clockOf a) i u v q := by
    by_cases hi : i < rank a r
    · obtain ⟨u,v,q,hg⟩ := h.gate hi
      exact ⟨u,v,q,fun _ => hg⟩
    exact ⟨0,0,0,fun h => (hi h).elim⟩
  choose u v q he using aux
  exact ⟨⟨traceValue a,clockOf a,u,v,q,
    by simp [traceValue,first_zero,relative,tick,rank,h.chain.1],
    by simp [clockOf,first_zero,tick,rank],fun ha hb => clock_mono hb ha,
    fun _ hi => h.trace_increasing hi,he⟩,trace_rank a r⟩

def Ends (tr : Trace B) (N j n : ℕ) : Prop :=
  tr.x B * 2^(N+j) = (n:ℝ) * 2^B

theorem extract (hn : 2^N ≤ n) (hs : stableLength n ≤ N+s) :
    ∃ B ≤ 6*s, ∃ j ≤ s, ∃ tr : Trace B, Ends tr N j n := by
  obtain ⟨h,hh⟩ := stable_witness n
  let r := length (2^h*n)
  have he : N+h ≤ r := shift_lower hn h
  have hr : r ≤ N+h+s := by unfold r; omega
  have hpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  obtain ⟨a,ha,hi,e⟩ := shortest_increasing (show 0 < 2^h*n by positivity)
  have v : Valid a r := ⟨ha,hi⟩
  obtain ⟨tr,htr⟩ := v.trace
  have hlow : 2^(N+h) ≤ a r := by
    unfold r
    rw [e,pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ hn
  refine ⟨_,v.few hlow hr,r-(N+h),by omega,tr,?_⟩
  rw [Ends,htr,relative,div_mul_eq_mul_div,div_eq_iff (by positivity)]
  have hre : a r = 2^h*n := e
  rw [hre,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm ((2:ℝ)^h),mul_assoc,
    ← pow_add,mul_assoc,← pow_add,split_time]
  rw [show h + (N+(r-(N+h))) = r by omega]

variable (tr : Trace B)

theorem Trace.le (hi : i ≤ j) (hj : j ≤ B) : tr.x i ≤ tr.x j := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (tr.inc j hj).le

theorem Trace.pos (hi : i ≤ B) : 0 < tr.x i :=
  lt_of_lt_of_le (by rw [tr.start];norm_num) (tr.le (Nat.zero_le i) hi)

theorem Trace.double (hi : i < B) : tr.x (i+1) ≤ 2*tr.x i := by
  have g := tr.gate i hi
  rw [g.sum,two_mul]
  have hl := tr.le g.left hi.le
  exact add_le_add hl (g.larger.trans hl)

theorem Trace.bound (hi : i ≤ B) : tr.x i ≤ 2^i := by
  induction i with
  | zero => simp [tr.start]
  | succ i ih =>
    rw [pow_succ']
    exact (tr.double hi).trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))

theorem Trace.budget (he : Ends tr N j n) (hn : 2^N ≤ n) (hj : j ≤ s) :
    (2:ℝ)^B ≤ tr.x B * 2^s := by
  have hp := tr.pos le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) hp.le)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^N)
  rw [mul_assoc,← pow_add (2:ℝ) j N,add_comm j,show tr.x B * 2^(N+j) = (n:ℝ) * 2^B from he,mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

end ChainLengths
