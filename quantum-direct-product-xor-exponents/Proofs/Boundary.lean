module

public import Proofs.Discount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two endpoint cases for the XOR exponent. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset Filter Topology
open scoped Classical

variable {X A : Type} [Fintype X] [Nonempty X] [Fintype A] {t d : ℕ}
    {enc : X → Cube A} {p F : Vec X} {r : ℝ}

theorem bias_endpoint (hp : law p) (hF : ∀ x,F x*F x = 1)
    (h : live enc (signed p F) d)
    (h0 : ∀ j : ℕ,j < d → ¬live enc (signed p F) j) :
    (biasRate enc (signed p F) d)^2 ≤ rate (atRate (trials enc (signed p F)) d) := by
  let w := rate (atRate (trials enc (signed p F)) d)
  have he := trials_regular hp hF (le_refl (d:ℝ)) h
  have hw : 0 < w := he.positive
  have hw' : w ≤ 1 := he.le_one
  have hstep (t : ℕ) (f : Word X 1 → ℝ) (hf : Transition enc 1 (d+t) f) :
      (w^2)^t * (payoff (signed p F) f)^2 ≤ w := by
    by_cases hz : t = 0
    · subst t
      rw [pow_zero,one_mul]
      have ht : (payoff (signed p F) f)^2 ∈ atRate (trials enc (signed p F)) d 1 :=
        ⟨f,by simpa using hf,le_rfl⟩
      simpa only [pow_one] using he.exponential (by decide : 0 < 1) ht (sq_nonneg _)
    have hh := trials_bound hp hF (show (payoff (signed p F) f)^2 ∈
      trials enc (signed p F) 1 (d+t) from ⟨f,hf,le_rfl⟩)
    refine le_trans (mul_le_of_le_one_right (by positivity) hh) ?_
    have ht := pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ hw.le hw' (n:=2))
      (Nat.one_le_iff_ne_zero.mpr hz)
    exact ht.trans (by rw [pow_one,sq];exact mul_le_of_le_one_left hw.le hw')
  have hc : Continuous (fun s : ℝ => (1-s)^2*(biasRate enc (signed p F) d)^2) := by fun_prop
  have hl := hc.continuousWithinAt (x:=(0:ℝ)) (s:=Set.Ioi 0)
  rw [ContinuousWithinAt] at hl
  simp only [sub_zero,one_pow,one_mul] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with s hs hs'
  have hu := delayed_discount hw hw' hs hs' h0 hstep
  have hx := bias_upper enc (signed p F) d (mul_pos hs hw)
    ((mul_le_of_le_one_right (le_of_lt hs) hw').trans_lt hs')
  rw [Real.rpow_natCast] at hx
  have hpos : 0 < s*w := mul_pos hs hw
  apply le_of_mul_le_mul_left _ (show 0 < ((s*w)^2)^d by positivity)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans hu

theorem bias_zero (hp : law p) (hF : ∀ x,F x*F x = 1) (hr : 0 ≤ r)
    (h0 : ¬∃ j : ℕ,j ≤ r ∧ live enc (signed p F) j) :
    biasRate enc (signed p F) r = 0 := by
  let d := ⌊r⌋₊+1
  have hpre (j : ℕ) (hj : j < d) : ¬live enc (signed p F) j := by
    intro he
    exact h0 ⟨j,le_trans (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hj)) (Nat.floor_le hr),he⟩
  have hd : r < d := by simpa [d] using Nat.lt_floor_add_one r
  let C := (biasRate enc (signed p F) r)^2
  have hC : C ≤ 0 := by
    have hc : Continuous (fun s : ℝ => (1-s)^2*C) := by fun_prop
    have ht : Continuous (fun s : ℝ => (s^2)^((d:ℝ)-r)) := by
      exact continuous_iff_continuousAt.mpr fun x =>
        ContinuousAt.rpow_const (by fun_prop) (Or.inr (sub_nonneg.mpr hd.le))
    have hl := hc.continuousWithinAt (x:=(0:ℝ)) (s:=Set.Ioi 0)
    have hu := ht.continuousWithinAt (x:=(0:ℝ)) (s:=Set.Ioi 0)
    rw [ContinuousWithinAt] at hl hu
    simp only [sub_zero,one_pow,one_mul] at hl
    simp only [zero_pow (by decide : 2 ≠ 0),Real.zero_rpow (sub_pos.mpr hd).ne'] at hu
    refine le_of_tendsto_of_tendsto hl hu ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with s hs hs'
    have hpos : 0 < s := hs
    have he := delayed_discount zero_lt_one le_rfl hs hs' hpre (k:=1)
      (fun t f hf => by simpa using trials_bound hp hF (show (payoff (signed p F) f)^2 ∈
        trials enc (signed p F) 1 (d+t) from ⟨f,hf,le_rfl⟩))
    simp only [mul_one] at he
    change (1-s)^2*C ≤ (s^2)^((d:ℝ)-r)
    rw [Real.rpow_sub (by positivity),Real.rpow_natCast,le_div_iff₀ (by positivity),mul_assoc,mul_comm C]
    exact (mul_le_mul_of_nonneg_left (bias_upper _ _ _ hs hs') (sq_nonneg _)).trans he
  exact sq_eq_zero_iff.mp (le_antisymm hC (sq_nonneg _))

theorem bias_alternative (hp : law p) (hF : ∀ x,F x*F x = 1) (hr : 0 ≤ r) :
    biasRate enc (signed p F) r = 0 ∨
    (Regular (atRate (trials enc (signed p F)) r) ∧
      (biasRate enc (signed p F) r)^2 ≤ rate (atRate (trials enc (signed p F)) r)) := by
  by_cases h : ∃ t : ℕ,t < r ∧ live enc (signed p F) t
  · obtain ⟨t,ht,he⟩ := h
    exact Or.inr ⟨trials_regular hp hF ht.le he,bias_interior hp hF ht he⟩
  by_cases k : ∃ t : ℕ,t ≤ r ∧ live enc (signed p F) t
  · obtain ⟨t,ht,he⟩ := k
    have eq := ht.eq_or_lt.resolve_right (fun hs => h ⟨t,hs,he⟩)
    subst r
    exact Or.inr ⟨trials_regular hp hF ht he,bias_endpoint hp hF he fun j hj hj' =>
      h ⟨j,by exact_mod_cast hj,hj'⟩⟩
  exact Or.inl (bias_zero hp hF hr k)

end DirectProduct
