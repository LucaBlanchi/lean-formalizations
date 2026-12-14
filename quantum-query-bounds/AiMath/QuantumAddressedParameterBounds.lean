module

public import AiMath.QuantumAddressedAsymptotic
public import AiMath.QuantumAddressedSampling

@[expose] public section

namespace AiMath.Quantum
open Filter Topology
set_option maxHeartbeats 1000000

/-- The printed address budget describes a polynomial-size table. -/
theorem addressed_addressCount_bounds (n : ℕ) (hn : 0<n) :
    (n:ℝ)^9 ≤ (2:ℝ)^(addressedAddressBits n) ∧
      (2:ℝ)^(addressedAddressBits n) ≤ 2*(n:ℝ)^9 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 ≤ 9*Real.log (n:ℝ)/Real.log 2 := by positivity
  have hlo := (div_le_iff₀ h2).mp (Nat.le_ceil (9*Real.log (n:ℝ)/Real.log 2))
  have hhi := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one ha).le h2.le
  have he : Real.exp ((addressedAddressBits n:ℝ)*Real.log 2) =
      (2:ℝ)^(addressedAddressBits n) := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  have hnexp : Real.exp (9*Real.log (n:ℝ)) = (n:ℝ)^9 := by
    rw [show (9:ℝ) = (9:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hnR]
  constructor
  · rw [← he,← hnexp]
    apply Real.exp_le_exp.mpr
    exact hlo
  · have hh : (addressedAddressBits n:ℝ)*Real.log 2 ≤ 9*Real.log (n:ℝ)+Real.log 2 := by
      dsimp only [addressedAddressBits]
      convert hhi using 1 <;> field_simp [h2.ne'] <;> ring
    calc
      _ = Real.exp ((addressedAddressBits n:ℝ)*Real.log 2) := he.symm
      _ ≤ Real.exp (9*Real.log (n:ℝ)+Real.log 2) := Real.exp_le_exp.mpr hh
      _ = 2*(n:ℝ)^9 := by rw [Real.exp_add,hnexp,Real.exp_log (by norm_num)]; ring

/-- The probability error budget is already strictly below one at finite size. -/
theorem addressed_finite_failure_budget (n m k : ℕ) (hn : 16 ≤ n) (hk : k≤n)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1/2)
    (hcountlo : (n:ℝ)^9 ≤ (2:ℝ)^m) (hcounthi : (2:ℝ)^m ≤ 2*(n:ℝ)^9)
    (hkp : 20*Real.log (n:ℝ) ≤ (k:ℝ)*p) :
    ((2:ℝ)^m)^2*(1-2*p*(1-p))^k + (2:ℝ)^m*Real.exp (-(20*Real.log (n:ℝ))) +
      (2:ℝ)^k*(2*Real.exp (-(2:ℝ)^m*(1/(n:ℝ)^3)^2/8)) < 1 := by
  have hnR : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hn1 : (1:ℝ) ≤ n := by linarith
  have hkR : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hex : Real.exp (-(20*Real.log (n:ℝ))) = 1/(n:ℝ)^20 := by
    rw [Real.exp_neg,show (20:ℝ) = (20:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hn0]
    simp only [one_div]
  have hbase : 0 ≤ 1-2*p*(1-p) := by nlinarith [sq_nonneg p]
  have hbaseexp : 1-2*p*(1-p) ≤ Real.exp (-p) := by
    apply le_trans _ (Real.add_one_le_exp (-p))
    nlinarith
  have hcoll : ((2:ℝ)^m)^2*(1-2*p*(1-p))^k ≤ 4/(n:ℝ)^2 := by
    have hb := pow_le_pow_left₀ hbase hbaseexp k
    rw [← Real.exp_nat_mul] at hb
    have he : Real.exp ((k:ℝ)*(-p)) ≤ 1/(n:ℝ)^20 := by
      rw [← hex]
      apply Real.exp_le_exp.mpr
      linarith
    have hM : ((2:ℝ)^m)^2 ≤ (2*(n:ℝ)^9)^2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).mpr hcounthi
    apply (mul_le_mul hM (hb.trans he) (pow_nonneg hbase k) (by positivity)).trans_eq
    field_simp <;> ring
  have hsizes : (2:ℝ)^m*Real.exp (-(20*Real.log (n:ℝ))) ≤ 2/(n:ℝ)^2 := by
    rw [hex]
    have hpw : (n:ℝ)^11 ≤ (n:ℝ)^20 := pow_le_pow_right₀ hn1 (by norm_num)
    have hi : 1/(n:ℝ)^20 ≤ 1/(n:ℝ)^11 := one_div_le_one_div_of_le (by positivity) hpw
    apply (mul_le_mul hcounthi hi (by positivity) (by positivity)).trans_eq
    field_simp <;> ring
  have hsquare : (n:ℝ)^9*(1/(n:ℝ)^3)^2 = (n:ℝ)^3 := by field_simp <;> ring
  have hn2 : (16:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have hn3 : 2*(n:ℝ) ≤ (n:ℝ)^3/8 := by
    have h := mul_le_mul_of_nonneg_right hn2 hn0.le
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hcountlo (sq_nonneg (1/(n:ℝ)^3))
  rw [hsquare] at hmul
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    exact h
  have hfourier : (2:ℝ)^k*(2*Real.exp (-(2:ℝ)^m*(1/(n:ℝ)^3)^2/8)) ≤ 2/(n+1:ℝ) := by
    have heq : (2:ℝ)^k*(2*Real.exp (-(2:ℝ)^m*(1/(n:ℝ)^3)^2/8)) =
        2*Real.exp ((k:ℝ)*Real.log 2-(2:ℝ)^m*(1/(n:ℝ)^3)^2/8) := by
      have h2k : (2:ℝ)^k = Real.exp ((k:ℝ)*Real.log 2) := by
        rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
      calc
        _ = 2*(Real.exp ((k:ℝ)*Real.log 2)*Real.exp (-(2:ℝ)^m*(1/(n:ℝ)^3)^2/8)) := by rw [h2k]; ring
        _ = _ := by rw [← Real.exp_add]; congr 1; congr 1; ring
    rw [heq]
    have hexp : Real.exp ((k:ℝ)*Real.log 2-(2:ℝ)^m*(1/(n:ℝ)^3)^2/8) ≤ Real.exp (-(n:ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hklog : (k:ℝ)*Real.log 2 ≤ n :=
        (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)).trans (by simpa using hkR)
      linarith
    apply (mul_le_mul_of_nonneg_left hexp (by norm_num : (0:ℝ)≤2)).trans
    simp only [Real.exp_neg,← one_div]
    have he := Real.add_one_le_exp (n:ℝ)
    apply (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity : 0<(n+1:ℝ)) he) (by norm_num : (0:ℝ)≤2)).trans_eq
    ring
  have hb : 4/(n:ℝ)^2+2/(n:ℝ)^2+2/(n+1:ℝ) < 1 := by
    have h1 : 4/(n:ℝ)^2 ≤ 4/256 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    have h2 : 2/(n:ℝ)^2 ≤ 2/256 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    have h3 : 2/(n+1:ℝ) ≤ 2/17 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  exact lt_of_le_of_lt (add_le_add (add_le_add hcoll hsizes) hfourier) hb

end AiMath.Quantum
