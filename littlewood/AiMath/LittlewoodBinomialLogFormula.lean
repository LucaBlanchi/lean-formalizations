module

public import AiMath.LittlewoodQuantitativeStirling
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace AiMath.Littlewood

noncomputable def binomialPointMass (m k : ℕ) : ℝ := (m.choose k:ℝ)/(2:ℝ)^m

/-- Exact logarithmic identity, keeping the Stirling remainders visible.
The two positive factorial arguments are parametrized by their imbalance. -/
theorem binomial_point_mass_log_formula (k l : ℕ) (hk : 0<k) (hl : 0<l) (u : ℝ)
    (hkparam : (k:ℝ)=((k+l:ℕ):ℝ)*(1-u)/2)
    (hlparam : (l:ℝ)=((k+l:ℕ):ℝ)*(1+u)/2) :
    Real.log (binomialPointMass (k+l) k)=
      Real.log (Real.sqrt (2/(Real.pi*((k+l:ℕ):ℝ))))-
      ((k+l:ℕ):ℝ)/2*((1+u)*Real.log (1+u)+(1-u)*Real.log (1-u))-
      Real.log (1-u^2)/2+logStirlingRemainder (k+l)-logStirlingRemainder k-logStirlingRemainder l := by
  let M := ((k+l:ℕ):ℝ)
  have hM : 0<M := by dsimp [M]; positivity
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hlR : (0:ℝ)<l := by exact_mod_cast hl
  have hminus : 0<1-u := by
    have hh : 0<M*(1-u) := by change 0<((k+l:ℕ):ℝ)*(1-u); linarith
    exact (mul_pos_iff_of_pos_left hM).mp hh
  have hplus : 0<1+u := by
    have hh : 0<M*(1+u) := by change 0<((k+l:ℕ):ℝ)*(1+u); linarith
    exact (mul_pos_iff_of_pos_left hM).mp hh
  have hunit : 0<1-u^2 := by nlinarith [mul_pos hminus hplus]
  have hlogk : Real.log (k:ℝ)=Real.log M+Real.log (1-u)-Real.log 2 := by
    rw [hkparam,Real.log_div (mul_ne_zero hM.ne' hminus.ne') (by norm_num),
      Real.log_mul hM.ne' hminus.ne']
  have hlogl : Real.log (l:ℝ)=Real.log M+Real.log (1+u)-Real.log 2 := by
    rw [hlparam,Real.log_div (mul_ne_zero hM.ne' hplus.ne') (by norm_num),
      Real.log_mul hM.ne' hplus.ne']
  have hlogunit : Real.log (1-u^2)=Real.log (1-u)+Real.log (1+u) := by
    rw [show 1-u^2=(1-u)*(1+u) by ring,Real.log_mul hminus.ne' hplus.ne']
  have hlogG : Real.log (Real.sqrt (2/(Real.pi*M)))=
      (Real.log 2-Real.log Real.pi-Real.log M)/2 := by
    rw [Real.log_sqrt (by positivity),Real.log_div (by norm_num) (mul_ne_zero Real.pi_pos.ne' hM.ne'),
      Real.log_mul Real.pi_pos.ne' hM.ne']
    ring
  have hkf : (0:ℝ)<k.factorial := by positivity
  have hlf : (0:ℝ)<l.factorial := by positivity
  have hch : (0:ℝ)<(k+l).choose k := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right k l)
  have hnat : (k+l).choose k*k.factorial*l.factorial=(k+l).factorial := by
    simpa only [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
  have hreal : ((k+l).choose k:ℝ)*(k.factorial:ℝ)*(l.factorial:ℝ)=((k+l).factorial:ℝ) := by
    exact_mod_cast hnat
  have hlogs := congrArg Real.log hreal
  rw [Real.log_mul (mul_ne_zero hch.ne' hkf.ne') hlf.ne',Real.log_mul hch.ne' hkf.ne'] at hlogs
  have hchoose : Real.log ((k+l).choose k:ℝ)=
      Real.log ((k+l).factorial:ℝ)-Real.log (k.factorial:ℝ)-Real.log (l.factorial:ℝ) := by linarith
  have hf (j : ℕ) : Real.log (j.factorial:ℝ)=
      (j:ℝ)*Real.log (j:ℝ)-(j:ℝ)+Real.log (j:ℝ)/2+Real.log (2*Real.pi)/2+
        logStirlingRemainder j := by dsimp [logStirlingRemainder]; ring
  rw [binomialPointMass,Real.log_div hch.ne' (by positivity),Real.log_pow,hchoose,
    hf (k+l),hf k,hf l,hlogk,hlogl,hlogunit,
    Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_pos.ne']
  change _=Real.log (Real.sqrt (2/(Real.pi*M)))-M/2*
    ((1+u)*Real.log (1+u)+(1-u)*Real.log (1-u))-
    (Real.log (1-u)+Real.log (1+u))/2+
    logStirlingRemainder (k+l)-logStirlingRemainder k-logStirlingRemainder l
  rw [hlogG,hkparam,hlparam]
  ring

#print axioms binomial_point_mass_log_formula
end AiMath.Littlewood
