module

public import Proofs.Gains.Amplify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Explicit constants for both assertions of Theorem 1. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset Filter Real

lemma size_bound {i k : ℕ} (h : i ≤ k) :
    base (data (5*k) k) (range i) + 1 ≤ 2^(109*k+45) := by
  have b := max_base (range_mono h) (5*k)
  rw [card_range] at b
  have b₁ : i*12 ≤ 2^(k+4) := by
    rw [pow_add]
    exact Nat.mul_le_mul (h.trans (Nat.lt_two_pow_self.le)) (by decide)
  have f : scale (5*k) k = 2^(108*k+40) := by
    rw [scale,stride,show (4:ℕ)=2^2 from rfl,←pow_mul,←pow_add]
    congr 1;omega
  have t := Nat.mul_le_mul_right (scale (5*k) k) b₁
  rw [mul_assoc] at t
  have z := b.trans t
  rw [f,←pow_add,show k+4+(108*k+40)=109*k+44 by omega] at z
  exact z.trans_lt (pow_lt_pow_right₀ (by decide) (by omega))

theorem prescribed (g : ℕ) (p : 0 < g) :
    ∃ n N : ℕ, Odd n ∧ 2^N ≤ n ∧ n < 2^(N+1) ∧ n ≤ 2^(2^(66000000*g)) ∧
      length n = stableLength n + g ∧ stableLength n ≤ N+2400000*g := by
  let k := 600000*g
  obtain ⟨i,h,e⟩ := prefix_gain (g:=g) (k:=k) (by unfold k;omega)
  have b := params (range_mono h) (show 4*(range i).card ≤ 5*k by rw [card_range];omega)
  refine ⟨_,_,b.odd,b.shell.1,b.shell.2,b.shell.2.le.trans ?_,e,?_⟩
  · exact Nat.pow_le_pow_right (by decide) ((size_bound h).trans
      (Nat.pow_le_pow_right (by decide) (by unfold k;omega)))
  rw [b.stable,card_range]
  unfold k at *
  omega

lemma scale_log (X : ℝ) (p : 1 < X) (g : ℕ)
    (h : 66000000*(g:ℝ) ≤ logb 2 (logb 2 X)) : (2:ℝ)^(2^(66000000*g):ℕ) ≤ X := by
  have b : (1:ℝ) < 2 := by norm_num
  have t := (le_logb_iff_rpow_le b (logb_pos b p)).mp h
  have r : (↑(2^(66000000*g):ℕ):ℝ) ≤ logb 2 X := by
    rw [Nat.cast_pow,Nat.cast_ofNat,←rpow_natCast,Nat.cast_mul,Nat.cast_ofNat]
    exact t
  rw [←rpow_natCast]
  exact (le_logb_iff_rpow_le b (by linarith)).mp r

theorem maximum :
    ∀ᶠ X : ℝ in atTop, ∃ n : ℕ, Odd n ∧ (n:ℝ) ≤ X ∧
      stableLength n + logb 2 (logb 2 X) / 132000000 ≤ (length n : ℝ) := by
  have f := tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_gt_atTop 1,(f.comp f).eventually (eventually_ge_atTop 132000000)]
    with X hx hX
  let x := logb 2 (logb 2 X)
  change 132000000 ≤ x at hX
  let g := ⌊x/66000000⌋₊
  have lo : (g:ℝ) ≤ x/66000000 := Nat.floor_le (by linarith)
  have hi : x/66000000 < (g:ℝ)+1 := Nat.lt_floor_add_one _
  have gp : 0 < g := by exact_mod_cast (show (0:ℝ) < g by linarith)
  obtain ⟨n,N,odd,_,_,size,e,_⟩ := prescribed g gp
  refine ⟨n,odd,le_trans ?_ (scale_log X hx g (by change _ ≤ x;linarith)),?_⟩
  · exact_mod_cast size
  rw [e,Nat.cast_add]
  exact add_le_add le_rfl (show x/132000000 ≤ (g:ℝ) by linarith)

end ChainLengths.Gains
