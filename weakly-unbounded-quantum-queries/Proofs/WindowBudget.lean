module

public import Proofs.WindowParallel
public import Proofs.WindowAdaptive
public import Proofs.WindowUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite, uniform cost bounds for every split in the interpolation theorem. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Window
open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] {r s q : ℕ} {d : ℕ}


open Real
theorem enough (h : 10 ≤ d) : 6*d^2 ≤ 2^d := by
  induction d,h using Nat.le_induction with
  | base => norm_num
  | succ d h ih => rw [pow_succ 2 d];nlinarith

theorem adaptive_lower (L : Form V) (h : 6*(r+s) ≤ Fintype.card V) :
    (r:ℝ)+s-1 ≤ cost (adaptive _) (fn (r:=r) (s:=s) L) := by
  refine lower_cost (adaptive_admits _) ?_
  intro q b hb
  have hc := adaptive_concentration L hb
  have hx : Fintype.card (Seq r s) = r+s := by simp [Seq]
  have hs := short_bound (V:=V) (I:=Seq r s) (q:=2*q) (by rwa [hx])
  rw [hx] at hs
  have hl := (mul_le_mul_of_nonneg_right hc (by positivity)).trans hs
  rw [mul_assoc, mul_comm 2 (Fintype.card (Seq r s → V):ℝ),mul_left_comm _ (Fintype.card _ :ℝ)] at hl
  have hu := le_of_mul_le_mul_left hl (by positivity)
  have hp := hb.1
  have he := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hu
  rw [logb_mul hp.ne' (by positivity),logb_mul (by positivity) (by norm_num),
    log_two_pow,log_two_pow,logb_self_eq_one (by norm_num)] at he
  push_cast at he
  have ht := hb.penalty
  rw [one_div,logb_inv] at ht
  rw [budget,one_div,logb_inv]
  linarith

theorem parallel_lower (h : 6*s ≤ 2^d) :
    2*(s:ℝ)+r*(d:ℝ)/2-1 ≤ cost (parallel _) (fn (r:=r) (s:=s) (dots (Fin d))) := by
  refine lower_cost (parallel_admits _) ?_
  intro q b hb
  have hu := parallel_bias (dots (Fin d)) (by rw [vector_card];exact h) hb
  rw [vector_card,Nat.cast_pow,Nat.cast_ofNat] at hu
  have hp := hb.1
  have he := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hu
  rw [logb_mul (by positivity) (by positivity),logb_mul (by positivity) hp.ne',
    logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
    logb_pow,log_two_pow,log_two_pow,log_two_pow,logb_pow,log_root (by positivity),
    log_two_pow,logb_self_eq_one (by norm_num)] at he
  push_cast at he
  rw [budget,one_div,logb_inv]
  linarith

theorem lab_penalty (hd : 10 ≤ d) (hk : r+s=d^2) :
    logb 2 (1/probability (Lab r s) (Cube (Fin d))) ≤ 8*d := by
  have : Nonempty (Lab r s) := Fintype.card_pos_iff.mp (by simp only [Lab,Seq,Fintype.card_sum,Fintype.card_fin];nlinarith)
  refine le_trans (logb_le_logb_of_le (by norm_num) ?_ ?_) (overhead (d:=d) (by omega))
  · unfold probability;positivity
  rw [probability,probability,one_div_one_div,one_div_one_div,Fintype.card_prod,
    Fintype.card_prod (α:=Tables _),table_card]
  have he : Fintype.card (Lab r s) ≤ 4*d^2 := by simp [Lab,Seq];omega
  gcongr

theorem pay {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    budget q (b*(1/x)) = q + logb 2 (1/b) + logb 2 x := by
  rw [budget,show 1/(b*(1/x)) = 1/b*x by rw [← div_eq_mul_one_div,div_div_eq_mul_div];ring,
    logb_mul (one_div_ne_zero hb.ne') hx.ne',add_assoc]

end WeakQueries.Window
