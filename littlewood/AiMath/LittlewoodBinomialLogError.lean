module

public import AiMath.LittlewoodBinomialLogFormula
public import AiMath.LittlewoodBinomialEntropyTaylor

@[expose] public section

namespace AiMath.Littlewood

/-- A finite uniform estimate in the central half of the binomial range.
The error is O(1/m+m*u^4), with an explicit constant. -/
theorem binomial_point_mass_log_error (k l : ℕ) (hk : 0<k) (hl : 0<l) (u : ℝ)
    (hkparam : (k:ℝ)=((k+l:ℕ):ℝ)*(1-u)/2)
    (hlparam : (l:ℝ)=((k+l:ℕ):ℝ)*(1+u)/2) (hu : |u|≤1/2) :
    |Real.log (binomialPointMass (k+l) k)-
      (Real.log (Real.sqrt (2/(Real.pi*((k+l:ℕ):ℝ))))-((k+l:ℕ):ℝ)*u^2/2)|≤
      4*(1/((k+l:ℕ):ℝ)+((k+l:ℕ):ℝ)*u^4) := by
  let M := ((k+l:ℕ):ℝ)
  let A := (1+u)*Real.log (1+u)+(1-u)*Real.log (1-u)-u^2
  let B := Real.log (1-u^2)
  let R := logStirlingRemainder (k+l)-logStirlingRemainder k-logStirlingRemainder l
  have hM : 0<M := by dsimp [M]; positivity
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hlR : (0:ℝ)<l := by exact_mod_cast hl
  have hub := abs_le.mp hu
  have hkm : M≤4*(k:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤1-u by linarith) hM.le
    change (k:ℝ)=M*(1-u)/2 at hkparam
    nlinarith
  have hlm : M≤4*(l:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤1+u by linarith) hM.le
    change (l:ℝ)=M*(1+u)/2 at hlparam
    nlinarith
  have hRm := logStirlingRemainder_bounds (show 0<k+l by omega)
  have hRk := logStirlingRemainder_bounds hk
  have hRl := logStirlingRemainder_bounds hl
  have hdm : 1/(12*M)≤1/M := div_le_div_of_nonneg_left (by norm_num) hM (by nlinarith)
  have hdk : 1/(12*(k:ℝ))≤1/M := div_le_div_of_nonneg_left (by norm_num) hM (by nlinarith)
  have hdl : 1/(12*(l:ℝ))≤1/M := div_le_div_of_nonneg_left (by norm_num) hM (by nlinarith)
  have hR : |R|≤3/M := by
    dsimp [R]
    have hh0 : 0≤1/M := by positivity
    have hm : logStirlingRemainder (k+l)≤1/M := hRm.2.trans hdm
    have hk' : logStirlingRemainder k≤1/M := hRk.2.trans hdk
    have hl' : logStirlingRemainder l≤1/M := hRl.2.trans hdl
    rw [show (3:ℝ)/M=3*(1/M) by ring]
    apply abs_le.mpr
    constructor <;> linarith [hRm.1,hRk.1,hRl.1]
  have hA : |(M/2)*A|≤(5/2:ℝ)*M*u^4 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤M/2)]
    have hh := mul_le_mul_of_nonneg_left (symmetric_binomial_entropy_error hu)
      (show 0≤M/2 by positivity)
    dsimp [A]
    nlinarith only [hh]
  have hB : |B/2|≤u^2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh := log_one_sub_square_bound hu
    dsimp [B]
    linarith
  have hident : Real.log (binomialPointMass (k+l) k)-
      (Real.log (Real.sqrt (2/(Real.pi*M)))-M*u^2/2)= -((M/2)*A)-B/2+R := by
    rw [binomial_point_mass_log_formula k l hk hl u hkparam hlparam]
    dsimp [A,B,R,M]
    ring
  change |Real.log (binomialPointMass (k+l) k)-
    (Real.log (Real.sqrt (2/(Real.pi*M)))-M*u^2/2)|≤4*(1/M+M*u^4)
  rw [hident]
  calc
    _ ≤ |-((M/2)*A)|+|B/2|+|R| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (le_refl _))
    _ = |(M/2)*A|+|B/2|+|R| := by rw [abs_neg]
    _ ≤ (5/2:ℝ)*M*u^4+u^2+3/M := add_le_add (add_le_add hA hB) hR
    _ ≤ _ := by
      have ham : 2*u^2-M*u^4≤1/M := by
        apply (le_div_iff₀ hM).mpr
        nlinarith [sq_nonneg (M*u^2-1)]
      have hnon : 0≤M*u^4 := by positivity
      have hinv : 0≤1/M := by positivity
      rw [show (3:ℝ)/M=3*(1/M) by ring]
      nlinarith

#print axioms binomial_point_mass_log_error
end AiMath.Littlewood
