module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.GCongr

@[expose] public section


namespace Matrices
open Real Filter Finset
noncomputable section

/-- After reversing the shells, the initial bounded range of scales is absorbed
by the convention that the real square root of a negative number is zero. -/
def shellEnvelope (a d b : ℝ) (k : ℕ) := exp (-b * sqrt (a*k - d))

theorem shellEnvelope_pos (a d b : ℝ) (k : ℕ) : 0 < shellEnvelope a d b k := exp_pos _

theorem shellEnvelope_summable {a b : ℝ} (ha : 0 < a) (d : ℝ) (hb : 0 < b) :
    Summable (shellEnvelope a d b) := by
  let c := b^4 * (a / 2)^2
  have hc : 0 < c := by unfold c; positivity
  have hs := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left (24/c)
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (max 1 (2*d/a)))] with k hk
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hk
  have hk' : 0 < (k : ℝ) := zero_lt_one.trans_le hk₁
  have hu : a / 2 * k ≤ a*k - d := by linarith [(div_le_iff₀ ha).mp hk₂]
  have hx : 0 ≤ a*k - d := (by positivity : 0 ≤ a / 2 * (k:ℝ)).trans hu
  have he := Real.pow_div_factorial_le_exp _ (show 0 ≤ b * sqrt (a*k-d) by positivity) 4
  have hpow : c * (k:ℝ)^2 ≤ (b * sqrt (a*k-d))^4 := by
    rw [mul_pow,show (sqrt (a*k-d))^4 = (a*k-d)^2 by
      rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt hx]]
    unfold c
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) (by positivity)
  have he' : c * (k:ℝ)^2 / 24 ≤ exp (b * sqrt (a*k-d)) := by
    norm_num [Nat.factorial] at he
    exact (div_le_div_of_nonneg_right hpow (by norm_num)).trans he
  rw [Real.norm_eq_abs,abs_of_pos (shellEnvelope_pos _ _ _ _),shellEnvelope,neg_mul,
    Real.exp_neg,← one_div,div_mul_div_comm,mul_one]
  exact (one_div_le_one_div_of_le (by positivity) he').trans_eq (by field_simp)

def shellLoss (H c b S : ℝ) :=
  if log S < H then 1 else exp (-c * sqrt (log S)) + S ^ (-b)

theorem shellLoss_le {H c b S a d : ℝ} (hH : 1 ≤ H) (hc : 0 < c) (hb : 0 < b)
    (hS : 0 < S) (k : ℕ) (hk : a*k - d ≤ log S) :
    shellLoss H c b S ≤ 2 * shellEnvelope a (d+H) (min c b) k := by
  have hH' : 0 ≤ H := zero_le_one.trans hH
  unfold shellLoss shellEnvelope
  split
  · rename_i h
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith : a*k-(d+H) ≤ 0),mul_zero,exp_zero]
    norm_num
  · rename_i h
    have hu : 1 ≤ log S := hH.trans (le_of_not_gt h)
    have h₁ : sqrt (a*k-(d+H)) ≤ sqrt (log S) := Real.sqrt_le_sqrt (by linarith)
    have h₂ : sqrt (log S) ≤ log S := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith, by nlinarith⟩
    rw [two_mul,Real.rpow_def_of_pos hS,mul_comm (log S),neg_mul,neg_mul,neg_mul]
    exact add_le_add (exp_le_exp.mpr (neg_le_neg (mul_le_mul (min_le_left _ _) h₁
      (sqrt_nonneg _) hc.le))) (exp_le_exp.mpr (neg_le_neg (mul_le_mul (min_le_right _ _)
        (h₁.trans h₂) (sqrt_nonneg _) hb.le)))

theorem shellLoss_sum {H c b a : ℝ} (hH : 1 ≤ H) (hc : 0 < c) (hb : 0 < b)
    (ha : 0 < a) (d : ℝ) (S : ℕ → ℝ) (J : ℕ)
    (hs : ∀ j ≤ J, 0 < S j) (hl : ∀ j ≤ J, a*((J-j:ℕ):ℝ)-d ≤ log (S j)) :
    ∑ j ∈ range (J+1),shellLoss H c b (S j) ≤ 2 * ∑' k,shellEnvelope a (d+H) (min c b) k := by
  rw [← sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  have hh (k : ℕ) (hk : k ∈ range (J+1)) :
      shellLoss H c b (S (J-k)) ≤ 2 * shellEnvelope a (d+H) (min c b) k := by
    have h := mem_range.mp hk
    have hu := hl (J-k) (Nat.sub_le _ _)
    rw [show J-(J-k) = k by omega] at hu
    exact shellLoss_le hH hc hb (hs _ (Nat.sub_le _ _)) k hu
  refine (sum_le_sum hh).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((shellEnvelope_summable ha (d+H) (lt_min hc hb)).sum_le_tsum _
      (fun i _ => (shellEnvelope_pos _ _ _ i).le)) (by norm_num)

end
end Matrices

namespace Matrices
open Real Finset
noncomputable section

def lineScale (n : ℕ) (T : ℝ) (j : ℕ) := T / ((2:ℝ)^j)^((1:ℝ)/((n-1 : ℕ):ℝ))

theorem lineScale_pos (n : ℕ) {T : ℝ} (ht : 0 < T) (j : ℕ) : 0 < lineScale n T j := by
  unfold lineScale
  positivity

theorem lineScale_log_lower {n : ℕ} (hn : 2 ≤ n) {C T : ℝ} (hC : 0 < C) (ht : 0 < T)
    {J : ℕ} (hJ : (2:ℝ)^J ≤ C*T^(n-1)) {j : ℕ} (hj : j ≤ J) :
    log 2 / ((n-1 : ℕ):ℝ) * ((J-j : ℕ):ℝ) - log C / ((n-1 : ℕ):ℝ) ≤
      log (lineScale n T j) := by
  have hd : 0 < ((n-1 : ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have he := log_le_log (by positivity) hJ
  rw [log_pow,log_mul hC.ne' (by positivity),log_pow] at he
  rw [lineScale,log_div ht.ne' (by positivity),log_rpow (by positivity),log_pow,Nat.cast_sub hj]
  field_simp
  linarith

theorem lineScale_sum {n : ℕ} (hn : 2 ≤ n) {C H c b : ℝ} (hC : 0 < C)
    (hH : 1 ≤ H) (hc : 0 < c) (hb : 0 < b) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T : ℝ}, 0 < T → ∀ {J : ℕ}, (2:ℝ)^J ≤ C*T^(n-1) →
      ∑ j ∈ range (J+1),shellLoss H c b (lineScale n T j) ≤ B := by
  let a := log 2 / ((n-1 : ℕ):ℝ)
  let d := log C / ((n-1 : ℕ):ℝ)
  have ha : 0 < a := div_pos (log_pos (by norm_num)) (Nat.cast_pos.mpr (by omega))
  let B := 2 * ∑' k,shellEnvelope a (d+H) (min c b) k
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),fun {T} ht {J} hJ => ?_⟩
  exact (shellLoss_sum hH hc hb ha d (lineScale n T) J (fun j _ => lineScale_pos n ht j)
    (fun _ hj => lineScale_log_lower hn hC ht hJ hj)).trans (le_max_right _ _)

end
end Matrices
