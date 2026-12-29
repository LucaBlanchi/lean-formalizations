module

public import Proofs.Digits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact lengths, via odd parts for the lower bound and a shell decomposition
for the upper bound. -/
@[expose] public section
namespace ChainLengths
open Finset
open scoped Classical

variable {N s n k b r i j h l : ℕ} {f : ℕ → ℕ}

theorem size_length (hf : f = length ∨ f = stableLength) (hn : 0 < n) :
    n ≤ 2^f n := by
  rcases hf with rfl|rfl
  · exact (stable_bound hn).trans (Nat.pow_le_pow_right (by decide) (stable_le n))
  exact stable_bound hn

theorem hits (hf : f = length ∨ f = stableLength) (hn : 0 < n) (hr : length n ≤ r) :
    ∃ i : ℕ, f (2^i*n) = r := by
  have large (j : ℕ) : j ≤ f (2^j*n) := by
    have := shift_lower (N:=0) hn j
    rcases hf with rfl|rfl
    · omega
    obtain ⟨k,hk⟩ := stable_witness (2^j*n)
    have aux := shift_lower (N:=j) (show 2^j ≤ 2^j*n from Nat.le_mul_of_pos_right _ hn) k
    omega
  have ex : ∃ i : ℕ, r ≤ f (2^i*n) := ⟨r,large r⟩
  have he := Nat.find_spec ex
  refine ⟨Nat.find ex, le_antisymm ?_ he⟩
  cases h : Nat.find ex with
  | zero =>
    simp only [pow_zero,one_mul]
    rcases hf with rfl|rfl
    · exact hr
    exact (stable_le _).trans hr
  | succ i =>
    have hl := Nat.find_min ex (show i < Nat.find ex by omega)
    rw [pow_succ',mul_assoc]
    have hp : 0 < 2^i*n := by positivity
    rcases hf with rfl|rfl
    · have h' := ((minimal hp).doubles 1).le
      rw [pow_one] at h'
      omega
    rw [stable_double hp]
    omega

theorem odd_orbits (h : 2^k*(2*i+1) = 2^l*(2*j+1)) : i = j := by
  induction k generalizing l with
  | zero =>
    rcases l with _|l
    · simp at h;omega
    rw [pow_zero,one_mul,pow_succ',mul_assoc] at h
    omega
  | succ k ih =>
    rcases l with _|l
    · rw [pow_zero,one_mul,pow_succ',mul_assoc] at h
      omega
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc] at h
    exact ih (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)

theorem exact_lower (hf : f = length ∨ f = stableLength) (hb : 1 ≤ b)
    (hr : N+N/b+2^b ≤ r) : 2^N ≤ exactCount f r := by
  have aux (i : ℕ) (hi : i ∈ range (2^N)) : ∃ k : ℕ, f (2^k*(2*i+1)) = r := by
    have h := mem_range.mp hi
    have h' : 2*i+1 < 2^(N+1) := by rw [pow_succ];omega
    exact hits hf (by omega) ((length_digits hb (by omega) h').trans hr)
  choose! k hk using aux
  let g (i : ℕ) := 2^(k i)*(2*i+1)
  have hm : Set.MapsTo g ↑(range (2^N)) ↑((Icc 1 (2^r)).filter fun n => f n = r) := by
    intro i hi
    have he : f (g i) = r := hk i hi
    have pos : 0 < g i := by unfold g;positivity
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,by rw [← he];exact size_length hf pos⟩,he⟩
  simpa only [card_range,exactCount] using card_le_card_of_injOn g hm
    (fun _ _ _ _ h => odd_orbits h)

set_option exponentiation.threshold 1024 in
theorem shell_bound (hr : 2^513 ≤ r) (ha : 1 ≤ s) (h : (Nat.log 2 r+227)*s ≤ r)
    (hi : i ≤ r) : count stableLength i s ≤ 2^(r-s) := by
  rw [add_mul] at h
  have hh : 2^512+s ≤ r := by omega
  by_cases sm : i ≤ r-s
  · exact (count_total _ _ _).trans (Nat.pow_le_pow_right (by decide) sm)
  refine (large_count (N:=i) (by omega) ha (by omega)).trans ?_
  have h' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
  calc
    _ ≤ (2^225*2^(Nat.log 2 r+1))^s := Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (hi.trans h'.le)) _
    _ ≤ _ := by
      rw [← pow_add,← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      rw [show 225+(Nat.log 2 r+1) = Nat.log 2 r+226 by omega]
      rw [add_mul]
      omega

theorem exact_upper (hf : f = length ∨ f = stableLength)
    (hr : 2^513 ≤ r) (ha : 1 ≤ s) (h : (Nat.log 2 r+227)*s ≤ r) :
    exactCount f r ≤ 2^(r-s+Nat.log 2 r+1) := by
  let V (i : ℕ) := (Ico (2^i) (2^(i+1))).filter fun n => stableLength n ≤ r
  have sub : ((Icc 1 (2^r)).filter fun n => f n = r) ⊆ (range (r+1)).biUnion V := by
    intro n hn
    obtain ⟨hl,he⟩ := mem_filter.mp hn
    obtain ⟨hp,hu⟩ := mem_Icc.mp hl
    have low := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    have up := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hr' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (low.trans hu)
    have le : stableLength n ≤ r := by
      rcases hf with rfl|rfl
      · exact (stable_le n).trans he.le
      exact he.le
    exact mem_biUnion.mpr ⟨Nat.log 2 n,mem_range.mpr (by omega),
      mem_filter.mpr ⟨mem_Ico.mpr ⟨low,up⟩,le⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g:=fun _ => 2^(r-s)) ?_).trans ?_
  · intro i hi
    have hl := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases sm : i ≤ r-s
    · have hcard : (V i).card ≤ (Ico (2^i) (2^(i+1))).card := card_le_card (filter_subset _ _)
      rw [Nat.card_Ico,pow_succ] at hcard
      exact (show (V i).card ≤ 2^i by omega).trans (Nat.pow_le_pow_right (by decide) sm)
    refine le_trans (card_le_card ?_) (shell_bound hr ha h hl)
    intro n hn
    obtain ⟨lo,he⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨lo,by omega⟩
  rw [sum_const,card_range,smul_eq_mul,add_assoc,pow_add,mul_comm (r+1)]
  exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide) r)

end ChainLengths
