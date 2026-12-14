module

public import AiMath.LittlewoodBinaryDivisors
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Log

@[expose] public section

set_option maxHeartbeats 1000000

namespace AiMath.Littlewood
open Polynomial Filter
open scoped BigOperators Classical Topology

/-- The paper's moving degree cutoff, with both its contributions explicit. -/
theorem binary_divisor_analytic_bound (D : (ZMod 2)[X]) (hD : D ≠ 0)
    (N : ℕ) (hN : 2 ≤ N) (hdeg : D.natDegree ≤ N) :
    (Nat.card (MonicDivisor D):ℝ) ≤
      Real.exp (4*Real.sqrt (N:ℝ)*Real.log (N:ℝ) + 2*(Real.log 2)^2*N/Real.log (N:ℝ)) := by
  let L := Nat.log2 N/2
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hlog : 0<Real.log (N:ℝ) := Real.log_pos hN1
  have hlog2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hL : 0<(L+1:ℝ) := by positivity
  have hp : (2^L)^2 ≤ N := by
    rw [← pow_mul]
    apply (Nat.pow_le_pow_right (by norm_num : 0<2) (show L*2 ≤ Nat.log2 N by dsimp [L]; omega)).trans
    exact Nat.log2_self_le (by omega)
  have hroot : (2:ℝ)^L ≤ Real.sqrt (N:ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hp)
  have hpool : ((2^(L+1):ℕ):ℝ) ≤ 2*Real.sqrt (N:ℝ) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have hlogs : Real.log (N+1:ℝ) ≤ 2*Real.log (N:ℝ) := by
    have hl2 : Real.log 2 ≤ Real.log (N:ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    calc
      _ ≤ Real.log (2*(N:ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2+Real.log (N:ℝ) := Real.log_mul (by norm_num) hN0.ne'
      _ ≤ _ := by linarith
  have hlogL : Real.log (N:ℝ) ≤ 2*(L+1:ℝ)*Real.log 2 := by
    have hnlt : (N:ℝ)<(2:ℝ)^(Nat.log2 N+1) := by exact_mod_cast (Nat.lt_log2_self (n:=N))
    have hx := Real.log_le_log hN0 hnlt.le
    rw [Real.log_pow] at hx
    have he : Nat.log2 N+1 ≤ 2*(L+1) := by dsimp [L]; omega
    have heR : ((Nat.log2 N+1:ℕ):ℝ) ≤ 2*(L+1:ℝ) := by exact_mod_cast he
    exact hx.trans (mul_le_mul_of_nonneg_right heR hlog2)
  have hinv : 1/(L+1:ℝ) ≤ (2*Real.log 2)/Real.log (N:ℝ) := by
    apply (div_le_div_iff₀ hL hlog).mpr
    nlinarith
  have hlarge : ((N/(L+1):ℕ):ℝ)*Real.log 2 ≤
      2*(Real.log 2)^2*N/Real.log (N:ℝ) := by
    calc
      _ ≤ ((N:ℝ)/(L+1:ℝ))*Real.log 2 := by
        apply mul_le_mul_of_nonneg_right _ hlog2
        simpa only [Nat.cast_add,Nat.cast_one] using (Nat.cast_div_le (α:=ℝ) (m:=N) (n:=L+1))
      _ = ((N:ℝ)*Real.log 2)*(1/(L+1:ℝ)) := by ring
      _ ≤ ((N:ℝ)*Real.log 2)*((2*Real.log 2)/Real.log (N:ℝ)) :=
        mul_le_mul_of_nonneg_left hinv (mul_nonneg hN0.le hlog2)
      _ = _ := by ring
  have hsmall : ((2^(L+1):ℕ):ℝ)*Real.log (N+1:ℝ) ≤
      4*Real.sqrt (N:ℝ)*Real.log (N:ℝ) := by
    calc
      _ ≤ (2*Real.sqrt (N:ℝ))*(2*Real.log (N:ℝ)) :=
        mul_le_mul hpool hlogs (Real.log_nonneg (by exact_mod_cast (Nat.le_add_left 1 N))) (by positivity)
      _ = _ := by ring
  calc
    (Nat.card (MonicDivisor D):ℝ) ≤ (N+1:ℝ)^(2^(L+1)) * (2:ℝ)^(N/(L+1)) := by
      exact_mod_cast binary_divisor_cutoff_bound D hD N hdeg L
    _ = Real.exp (((2^(L+1):ℕ):ℝ)*Real.log (N+1:ℝ) +
        ((N/(L+1):ℕ):ℝ)*Real.log 2) := by
      rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,
        Real.exp_log (by positivity),Real.exp_log (by norm_num)]
    _ ≤ _ := Real.exp_le_exp.mpr (add_le_add hsmall hlarge)

/-- The small-factor contribution is eventually at most N/log N. -/
theorem eventually_sqrt_log_le_linear_div_log :
    ∀ᶠ N : ℕ in atTop,
      4*Real.sqrt (N:ℝ)*Real.log (N:ℝ) ≤ (N:ℝ)/Real.log (N:ℝ) := by
  have ht : Tendsto (fun N : ℕ => 4*Real.log (N:ℝ)^2/Real.sqrt (N:ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/2)).comp_tendsto
      (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop)
    simpa only [Function.comp_def,Real.rpow_two,Real.sqrt_eq_rpow,mul_zero,mul_div_assoc] using
      h.tendsto_div_nhds_zero.const_mul 4
  filter_upwards [eventually_ge_atTop 2,ht.eventually_le_const zero_lt_one] with N hN hsmall
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hlog : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hsqrt := Real.sqrt_pos.mpr hN0
  have hscale := (div_le_iff₀ hsqrt).mp hsmall
  apply (le_div_iff₀ hlog).mpr
  have hmul := mul_le_mul_of_nonneg_left hscale (Real.sqrt_nonneg (N:ℝ))
  have hsq := Real.sq_sqrt hN0.le
  nlinarith

/-- A uniform exp(O(N/log N)) bound on all monic divisors of every nonzero
binary polynomial of degree at most N. No squarefreeness is imposed. -/
theorem uniform_binary_divisor_count :
    ∃ N₀ : ℕ, 2≤N₀ ∧ ∀ N : ℕ, N₀≤N → ∀ D : (ZMod 2)[X],
      D ≠ 0 → D.natDegree ≤ N →
      (Nat.card (MonicDivisor D):ℝ) ≤ Real.exp (3*(N:ℝ)/Real.log (N:ℝ)) := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp eventually_sqrt_log_le_linear_div_log
  refine ⟨max 2 N₀,le_max_left _ _,?_⟩
  intro N hN D hD hdeg
  have hn : 2≤N := (le_max_left _ _).trans hN
  apply (binary_divisor_analytic_bound D hD N hn hdeg).trans
  apply Real.exp_le_exp.mpr
  have hsmall := hN₀ N ((le_max_right _ _).trans hN)
  have hlog0 : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have hlog2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2' : Real.log 2≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hcoef : 2*(Real.log 2)^2 ≤ 2 := by nlinarith
  have hcost : 2*(Real.log 2)^2*(N:ℝ)/Real.log (N:ℝ) ≤ 2*(N:ℝ)/Real.log (N:ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg N)) hlog0
  calc
    _ ≤ (N:ℝ)/Real.log (N:ℝ)+2*(N:ℝ)/Real.log (N:ℝ) := add_le_add hsmall hcost
    _ = _ := by ring

#print axioms uniform_binary_divisor_count
end AiMath.Littlewood
