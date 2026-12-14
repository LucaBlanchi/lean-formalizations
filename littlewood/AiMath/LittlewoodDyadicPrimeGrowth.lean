module

public import AiMath.LittlewoodDyadicPrimeProduct
public import OdlyzkoPoonen.Analysis.ChebyshevInterval

@[expose] public section

namespace AiMath.Littlewood
open Polynomial Nat OdlyzkoPoonen Filter
open scoped Classical BigOperators Topology

/-- The full product of primes in (n,2n] has exponential growth. The
proof retains that product in Erdős's binomial argument and controls the
square-root error; it assumes no prime number theorem. -/
theorem eventually_exp_le_dyadic_prime_product :
    ∀ᶠ n : ℕ in atTop,
      Real.exp ((Real.log 4/6)*(n:ℝ))≤(primeIntervalProduct n (2*n):ℝ) := by
  have hlog4 : 0<Real.log 4 := Real.log_pos (by norm_num)
  have h2n : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<2)).mpr tendsto_natCast_atTop_atTop
  have hs := tendsto_log_div_sqrt_atTop.comp h2n
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,
    hs.eventually_le_const (by positivity : 0<Real.log 4/24),
    hl.eventually_le_const (by positivity : 0<Real.log 4/12)] with n hn hs hl
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have h2npos : (0:ℝ)<2*(n:ℝ) := by positivity
  have hP : (0:ℝ)<(primeIntervalProduct n (2*n):ℝ) := by exact_mod_cast primeIntervalProduct_pos n (2*n)
  have hbound := centralBinom_le_small_cost_mul_dyadic_product (show 2<n by omega)
  have hnat : (4:ℕ)^n≤n*((2*n)^Nat.sqrt (2*n)*4^(2*n/3)*primeIntervalProduct n (2*n)) :=
    (four_pow_lt_mul_centralBinom n hn).le.trans (Nat.mul_le_mul_left n hbound)
  have hreal : (4:ℝ)^n≤(n:ℝ)*((2*(n:ℝ))^Nat.sqrt (2*n)*(4:ℝ)^(2*n/3)*(primeIntervalProduct n (2*n):ℝ)) := by
    exact_mod_cast hnat
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<(4:ℝ)^n) hreal
  have hform : Real.log ((n:ℝ)*((2*(n:ℝ))^Nat.sqrt (2*n)*(4:ℝ)^(2*n/3)*
      (primeIntervalProduct n (2*n):ℝ)))=
      Real.log (n:ℝ)+(Nat.sqrt (2*n):ℝ)*Real.log (2*(n:ℝ))+
        ((2*n/3:ℕ):ℝ)*Real.log 4+Real.log (primeIntervalProduct n (2*n):ℝ) := by
    rw [Real.log_mul,Real.log_mul,Real.log_mul,Real.log_pow,Real.log_pow] <;> first | positivity | ring
  rw [Real.log_pow,hform] at hlog
  have hsqrt : (Nat.sqrt (2*n):ℝ)≤Real.sqrt (2*(n:ℝ)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (Real.nat_sqrt_le_real_sqrt : (Nat.sqrt (2*n):ℝ)≤Real.sqrt ((2*n:ℕ):ℝ))
  have hlog2n : 0≤Real.log (2*(n:ℝ)) := Real.log_nonneg (by linarith)
  have hs' : Real.log (2*(n:ℝ))≤(Real.log 4/24)*Real.sqrt (2*(n:ℝ)) :=
    (div_le_iff₀ (Real.sqrt_pos.mpr h2npos)).mp hs
  have herr : (Nat.sqrt (2*n):ℝ)*Real.log (2*(n:ℝ))≤(Real.log 4/12)*(n:ℝ) := by
    calc
      _≤Real.sqrt (2*(n:ℝ))*Real.log (2*(n:ℝ)) := mul_le_mul_of_nonneg_right hsqrt hlog2n
      _≤Real.sqrt (2*(n:ℝ))*((Real.log 4/24)*Real.sqrt (2*(n:ℝ))) :=
        mul_le_mul_of_nonneg_left hs' (Real.sqrt_nonneg _)
      _=(Real.log 4/24)*(Real.sqrt (2*(n:ℝ)))^2 := by ring
      _=_ := by rw [Real.sq_sqrt h2npos.le]; ring
  have hl' : Real.log (n:ℝ)≤(Real.log 4/12)*(n:ℝ) := (div_le_iff₀ hn0).mp hl
  have hdiv : ((2*n/3:ℕ):ℝ)≤2*(n:ℝ)/3 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (Nat.cast_div_le : ((2*n/3:ℕ):ℝ)≤((2*n:ℕ):ℝ)/(3:ℝ))
  have hterm := mul_le_mul_of_nonneg_right hdiv hlog4.le
  have hproduct : (Real.log 4/6)*(n:ℝ)≤Real.log (primeIntervalProduct n (2*n):ℝ) := by nlinarith
  exact (Real.exp_le_exp.mpr hproduct).trans_eq (Real.exp_log hP)

#print axioms eventually_exp_le_dyadic_prime_product
end AiMath.Littlewood
