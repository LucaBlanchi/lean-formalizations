module

public import Proofs.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two assertions on typical and exact lengths, in the logarithmic
normalization of the manuscript. -/
@[expose] public section
namespace ChainLengths
open Real Finset

variable {N r n : ℕ} {f : ℕ → ℕ}

theorem typical_lengths (hN : 2^513 ≤ N) :
    let x := logb 2 N
    ∃ E : Finset ℕ, (E.card : ℝ) ≤ (2:ℝ)^((N:ℝ)-N/(4*x)) ∧
      ∀ n : ℕ, 2^N ≤ n → n < 2^(N+1) → n ∉ E →
        N + N/x - 228*N/x^2 ≤ (stableLength n:ℝ) ∧ stableLength n ≤ length n ∧
        (length n:ℝ) ≤ N + N/x + 10*N*logb 2 x/x^2 := by
  intro x
  obtain ⟨s,b,h⟩ := make_scales hN
  let E := (Ico (2^N) (2^(N+1))).filter fun n => stableLength n ≤ N+s
  have hs : s ≤ N := (Nat.le_mul_of_pos_left _ (by omega)).trans h.slim
  refine ⟨E,?_,?_⟩
  · have c : E.card ≤ 2^(N-s) := shell_bound hN h.spos h.slim le_rfl
    have e : (E.card:ℝ) ≤ (2:ℝ)^(N-s) := by exact_mod_cast c
    refine e.trans ?_
    rw [← Real.rpow_natCast,Nat.cast_sub hs]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_sub_left h.coarse _)
  intro n hn hu he
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hl : (N:ℝ)+s ≤ stableLength n := by
    exact_mod_cast (le_of_not_ge (show ¬ stableLength n ≤ N+s from
      fun t => he (mem_filter.mpr ⟨mem_Ico.mpr ⟨hn,hu⟩,t⟩)))
  have hb : (length n:ℝ) ≤ (N:ℝ) + ((N/b + 2^b : ℕ):ℝ) := by
    exact_mod_cast (show length n ≤ N+(N/b+2^b) by rw [← add_assoc]; exact length_digits h.bpos hp hu)
  refine ⟨?_,stable_le n,?_⟩
  · unfold x;linarith only [hl,h.slow]
  unfold x;linarith only [hb,h.fast]

theorem exact_lengths (hf : f = length ∨ f = stableLength) (hr : 2^513 ≤ r) :
    let x := logb 2 r
    let d := logb 2 (exactCount f r) - (r - r/x)
    (-(10*r*logb 2 x/x^2)) ≤ d ∧ d ≤ 229*r/x^2 := by
  intro x d
  obtain ⟨s,b,h⟩ := make_scales hr
  let A := r/b+2^b
  have hA : A ≤ r := h.cap
  have hr' : r-A+(r-A)/b+2^b ≤ r := by
    have := Nat.div_le_div_right (c:=b) (Nat.sub_le r A)
    unfold A at *
    omega
  have lo : (2:ℝ)^(r-A) ≤ exactCount f r := by exact_mod_cast exact_lower hf h.bpos hr'
  have up : (exactCount f r:ℝ) ≤ (2:ℝ)^(r-s+Nat.log 2 r+1) := by
    exact_mod_cast exact_upper hf hr h.spos h.slim
  have l := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) lo
  have u := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (lt_of_lt_of_le (by positivity) lo) up
  have hs : s ≤ r := (Nat.le_mul_of_pos_left _ (by omega)).trans h.slim
  rw [log_two_pow,Nat.cast_sub hA] at l
  rw [log_two_pow,Nat.cast_add,Nat.cast_add,Nat.cast_sub hs,Nat.cast_one] at u
  unfold d x A at *
  constructor
  · linarith only [l,h.fast]
  rw [mul_div_assoc]
  have low := h.slow
  rw [mul_div_assoc] at low
  linarith only [low,u,h.small]

end ChainLengths
