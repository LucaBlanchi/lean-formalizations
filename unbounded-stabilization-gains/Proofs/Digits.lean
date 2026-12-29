module

public import Proofs.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Digit expansion in base 2^b. All nonzero digits are precomputed once. -/
@[expose] public section
namespace ChainLengths
open Finset
open scoped Classical

variable {N s n k b r i j : ℕ}

def Dictionary (a : ℕ → ℕ) (r b : ℕ) := ∀ j, 0 < j → j < 2^b → ∃ i ≤ r, a i = j

theorem Dictionary.extend {a c : ℕ → ℕ} (h : Dictionary a r b)
    (e : ∀ i ≤ r, c i = a i) (hl : r ≤ s) : Dictionary c s b := by
  intro j hj h'
  obtain ⟨i,hi,he⟩ := h j hj h'
  exact ⟨i,hi.trans hl,(e _ hi).trans he⟩

theorem digits (hb : 1 ≤ b) (hn : 0 < n) (h : n < 2^(N+1)) :
    ∃ a r, r ≤ N+N/b+2^b ∧ Chain a r ∧ Dictionary a r b ∧ ∃ i ≤ r, a i = n := by
  induction N using Nat.strong_induction_on generalizing n with
  | h N ih =>
  by_cases small : n < 2^b
  · let a := fun i : ℕ => i+1
    have ha : Chain a (2^b-1) := by
      refine ⟨rfl,fun i _ => ⟨i,le_rfl,0,Nat.zero_le _,?_⟩⟩
      simp [a]
    have hd : Dictionary a (2^b-1) b := by
      intro j hj hj'
      exact ⟨j-1,by omega,by unfold a;omega⟩
    exact ⟨a,_,(Nat.sub_le _ _).trans (Nat.le_add_left _ _),ha,hd,hd n hn small⟩
  have large := le_of_not_gt small
  have hl := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (large.trans_lt h)
  have he : n/2^b < 2^(N-b+1) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,show N-b+1+b = N+1 by omega]
    exact h
  obtain ⟨a,r,hr,ha,hd,i,hi,hi'⟩ := ih (N-b) (by omega) (Nat.div_pos large (by positivity)) he
  have hdiv : N/b = (N-b)/b + 1 := by
    conv => lhs; lhs; rw [← Nat.sub_add_cancel (show b ≤ N by omega)]
    rw [Nat.add_div_right _ hb]
  obtain ⟨c,hc,ec,ce⟩ := ha.append hi hi
  obtain ⟨d,hD,ed,de⟩ := hc.doubles (b-1)
  have hd' := (hd.extend ec (Nat.le_succ r)).extend ed (Nat.le_add_right _ (b-1))
  rw [ce,hi',← two_mul,← mul_assoc,← pow_succ,Nat.sub_add_cancel hb] at de
  have eq := Nat.div_add_mod n (2^b)
  by_cases hz : n%2^b = 0
  · exact ⟨d,_,by omega,hD,hd',_,le_rfl,by rw [de];omega⟩
  obtain ⟨j,hj,hje⟩ := hd' _ (Nat.pos_of_ne_zero hz) (Nat.mod_lt n (by positivity))
  obtain ⟨e,he',ee,el⟩ := hD.append le_rfl hj
  exact ⟨e,_,by omega,he',hd'.extend ee (Nat.le_succ _),_,le_rfl,by rw [el,de,hje,eq]⟩

theorem length_digits (hb : 1 ≤ b) (hn : 0 < n) (h : n < 2^(N+1)) :
    length n ≤ N+N/b+2^b := by
  obtain ⟨a,r,hr,ha,_,i,hi,hi'⟩ := digits hb hn h
  exact (Reaches.le (show Reaches n i from ⟨a,ha.take hi,hi'⟩)).trans (hi.trans hr)

theorem stable_bound (hn : 0 < n) : n ≤ 2^stableLength n := by
  obtain ⟨h,hh⟩ := stable_witness n
  obtain ⟨a,ha,he⟩ := minimal (show 0 < 2^h*n by positivity)
  have hl := shift_lower (N:=0) hn h
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^h)
  rw [← pow_add,show h+stableLength n = length (2^h*n) by omega]
  exact he.ge.trans (ha.size le_rfl)

theorem stable_double (hn : 0 < n) : stableLength (2*n) = stableLength n + 1 := by
  have low (i : ℕ) := shift_lower (N:=0) hn i
  obtain ⟨h,hh⟩ := stable_witness (2*n)
  obtain ⟨k,hk⟩ := stable_witness n
  have he := (minimal (show 0 < 2^k*n by positivity)).doubles 1
  have aux (m i : ℕ) : stableLength m ≤ length (2^i*m)-i := Nat.sInf_le ⟨_,rfl⟩
  have lo := aux n (h+1)
  have hi := aux (2*n) k
  rw [pow_succ,mul_assoc] at lo
  have hl := low (h+1)
  rw [pow_succ,mul_assoc] at hl
  have h' := he.le
  rw [pow_one,← mul_assoc,mul_comm 2,mul_assoc] at h'
  omega

end ChainLengths
