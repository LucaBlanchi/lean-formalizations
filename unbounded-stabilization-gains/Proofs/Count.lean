module

public import Proofs.Pack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Counting stable and ordinary chains from the same injective code. -/
@[expose] public section
namespace ChainLengths
open Finset
open scoped Classical

variable {N s n k : ℕ}

theorem stable_le (n : ℕ) : stableLength n ≤ length n := by
  apply Nat.sInf_le
  exact ⟨0,by simp⟩

theorem standard_le_stable (N s : ℕ) : count length N s ≤ count stableLength N s := by
  apply card_le_card
  intro n hn
  obtain ⟨h,h'⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨h,(stable_le n).trans h'⟩

theorem count_total (f : ℕ → ℕ) (N s : ℕ) : count f N s ≤ 2^N := by
  unfold count
  refine (card_le_card (filter_subset _ _)).trans ?_
  rw [Nat.card_Ico,pow_succ]
  omega

set_option exponentiation.threshold 1024 in
theorem large_count (hN : 2^512 ≤ N) (hs : 1 ≤ s) (h : s ≤ N) :
    count stableLength N s ≤ (2^225*N)^s := by
  let k := Nat.log 2 N / 8
  have lg : 512 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) hN
  have hk : 64 ≤ k := by unfold k;omega
  have hu : 2^(8*k) ≤ N := (Nat.pow_le_pow_right (by decide)
    (Nat.mul_div_le (Nat.log 2 N) 8)).trans (Nat.pow_log_le_self _ (by have := hs.trans h; omega))
  have hv : N < 2^(8*k+8) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold k;omega))
  let S := (Ico (2^N) (2^(N+1))).filter fun n => stableLength n ≤ N+s
  have get (n : ℕ) (hn : n ∈ S) :
      ∃ B j, ∃ t : Trace B, B ≤ 6*s ∧ j ≤ s ∧ Ends t N j n := by
    obtain ⟨lo,le⟩ := mem_filter.mp hn
    obtain ⟨B,hb,j,hj,t,he⟩ := extract (mem_Ico.mp lo).1 le
    exact ⟨B,j,t,hb,hj,he⟩
  choose B j t ht using get
  let f (n : ℕ) := if hn : n ∈ S then (t n hn).code N s k (j n hn) else 0
  have hm : Set.MapsTo f ↑S ↑(range ((2^225*N)^s)) := by
    intro n hn
    obtain ⟨hb,hj,he⟩ := ht n hn
    rw [mem_coe,mem_range,show f n = _ from dite_eq_left (show n ∈ S from hn)]
    exact Trace.code_lt hk hs h (mem_Ico.mp (mem_filter.mp hn).1).1 hu hv hb hj he
  have hi : Set.InjOn f ↑S := by
    intro n hn m hm he
    obtain ⟨hb,hj,e⟩ := ht n hn
    obtain ⟨hb',hj',e'⟩ := ht m hm
    unfold f at he
    rw [dite_eq_left (show n ∈ S from hn),dite_eq_left (show m ∈ S from hm)] at he
    exact Trace.code_inj hk hs h hb hj e hb' hj' e' he
  simpa only [card_range,count,S] using card_le_card_of_injOn f hm hi

theorem upper_count : ∃ C : ℕ, 1 ≤ C ∧ ∀ N s : ℕ, 1 ≤ N → 1 ≤ s →
    count stableLength N s ≤ (C*N)^s := by
  obtain ⟨L,hL⟩ : ∃ L : ℕ, 2^512 ≤ L := ⟨_,le_rfl⟩
  refine ⟨2^L,one_le_pow₀ (by decide),?_⟩
  intro N s hN hs
  by_cases h : s ≤ N ∧ 2^512 ≤ N
  · exact (large_count h.2 hs h.1).trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))) _)
  have he : N ≤ L*s := by
    rcases not_and_or.mp h with hh|hh
    · exact (le_of_not_ge hh).trans (Nat.le_mul_of_pos_left _ (by omega))
    exact ((le_of_not_ge hh).trans hL).trans (Nat.le_mul_of_pos_right _ hs)
  rw [mul_pow,← pow_mul]
  exact (count_total _ _ _).trans ((Nat.pow_le_pow_right (by decide) he).trans
    (Nat.le_mul_of_pos_right _ (by positivity)))

end ChainLengths
