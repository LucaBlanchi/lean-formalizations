module

public import Proofs.GapCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Explicit bounds on the parallel to adaptive quantum cost ratio. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset Real Filter Topology
open scoped Classical

variable {d n : ℕ}

theorem free_ratio {P Q : ℝ} (hd : 2 ≤ d) (hp : 1 ≤ P) (hq : 1 ≤ Q)
    (lo : (d:ℝ)^2*(d-2-6*logb 2 d) ≤ P) (up : Q ≤ 2*(d:ℝ)^2+9*d) :
    d/2 - 4 - 3*logb 2 d ≤ P/Q := by
  let t := (d:ℝ)/2 - 4 - 3*logb 2 d
  by_cases h : 0 ≤ t
  · rw [le_div_iff₀ (by linarith)]
    refine (mul_le_mul_of_nonneg_left up h).trans ?_
    have hl := logb_nonneg (by norm_num : (1:ℝ) < 2)
      (by exact_mod_cast (show 1 ≤ d by omega) : (1:ℝ) ≤ d)
    unfold t
    linarith only [lo,sq_nonneg (d:ℝ),Nat.cast_nonneg (α:=ℝ) d,mul_nonneg (Nat.cast_nonneg d) hl]
  exact (not_le.mp h).le.trans (div_nonneg (by linarith) (by linarith))

def batchSpread (n : ℕ) := logb 2 n/2 - 7 - 4*logb 2 (logb 2 n)

theorem free_family (hn : bits 5 ≤ n) :
    ∃ f : Cube (Fin n) → Bit, nonconstant f ∧
      batchSpread n ≤ cost (parallel (Fin n)) f / cost (adaptive (Fin n)) f := by
  obtain ⟨d,hd,hb,hl⟩ := interpolate hn
  have : NeZero d := ⟨by omega⟩
  have hi : Fintype.card (Tables (d^2) × Cube (Fin d)) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_prod,table_card,vector_card,Fintype.card_fin];exact hb
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hi
  have he : 2^d ≤ n := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4*d^2)).trans hb
  have hc : (d:ℝ) ≤ logb 2 n := (log_two_pow d).ge.trans
    (logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast he))
  have hg := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hc
  have hf := (dots (Fin d)).free_nonconstant e
  have hd' : 2 ≤ d := by omega
  refine ⟨_,hf,le_trans ?_ (free_ratio hd' (positive_cost hf (.inr rfl)) (positive_cost hf (.inl rfl))
    (free_lower hd' e) (free_upper hd' e))⟩
  unfold batchSpread
  linarith

theorem batchSpread_limit :
    Tendsto (fun n : ℕ => batchSpread n/logb 2 n) atTop (𝓝 (1/2)) := by
  have t := (tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 1 one_ne_zero).comp logn_top
  simp only [Function.comp_def,pow_one,one_mul,add_zero] at t
  have eq (a : ℝ) : a/2/a=a/a/2 := div_right_comm _ _ _
  simpa only [batchSpread,sub_div,eq,mul_div_assoc,mul_zero,sub_zero] using
    ((normalized.div_const 2).sub (logn_top.const_div_atTop 7)).sub (t.const_mul 4)

theorem free_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∃ f : Cube (Fin n) → Bit, nonconstant f ∧
        (1/2-ε)*logb 2 n ≤ cost (parallel (Fin n)) f / cost (adaptive (Fin n)) f) ∧
      (∀ f : Cube (Fin n) → Bit, nonconstant f →
        cost (parallel (Fin n)) f / cost (adaptive (Fin n)) f ≤ (1+ε)*logb 2 n) := by
  have lo := batchSpread_limit.eventually (lt_mem_nhds (show (1:ℝ)/2-ε<1/2 by linarith))
  have hi := (add_limit 2).eventually (gt_mem_nhds (show (1:ℝ)<1+ε by linarith))
  filter_upwards [eventually_ge_atTop (bits 5),lo,hi,logn_top.eventually (eventually_gt_atTop 0)]
    with n hn hl hu hp
  obtain ⟨f,hf,h⟩ := free_family hn
  refine ⟨⟨f,hf,((lt_div_iff₀ hp).mp hl).le.trans h⟩,fun g hg => ?_⟩
  have hb := batch_upper g
  rw [Fintype.card_fin] at hb
  have l := positive_cost hg (P:=adaptive (Fin n)) (Or.inl rfl)
  have he := upper_logs ((by decide : 1 ≤ bits 5).trans hn)
  have hx := (div_lt_iff₀ hp).mp hu
  rw [div_le_iff₀ (by linarith)]
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

end WeakQueries
