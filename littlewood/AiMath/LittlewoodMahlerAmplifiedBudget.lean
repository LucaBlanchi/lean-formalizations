module

public import OdlyzkoPoonen.Analysis.MahlerParameterBudget

@[expose] public section

namespace AiMath.Littlewood

/-- The determinant budget with a larger fixed multiplicity. This is the
arithmetic step needed for the literal coefficient-one logarithmic scale
in the separation lemma. Construction of the actual prime family and
parameters is a separate obligation, not a hypothesis of a final theorem. -/
theorem mahler_amplified_parameter_budget {L k n s S B m : ℝ}
    (hL : 37152≤L) (hlog : 100000000≤Real.log L)
    (hk : 37152*L≤k) (hkup : k≤74304*L)
    (hn : L^2*Real.log L≤n) (hs : 0≤s) (hsup : s≤16*L^2)
    (hS : S≤256*L^4*Real.log L) (hB : 0≤B) (hBup : B≤32*L) (hm : 0≤m)
    (hmain : k*n/2≤(k^2+k+2*s)*B+(k+s)*(k+S)*m) :
    2/L^3≤m := by
  have hL0 : 0<L := by linarith
  have hL1 : 1≤L := by linarith
  have hl1 : 1≤Real.log L := by linarith
  have hk0 : 0≤k := by nlinarith
  have hk2 : k^2≤(74304*L)^2 := pow_le_pow_left₀ hk0 hkup 2
  have hLsq : L≤L^2 := by nlinarith
  have hA : k^2+k+2*s≤6000000000*L^2 := by
    have hk' : k≤74304*L^2 := hkup.trans (mul_le_mul_of_nonneg_left hLsq (by norm_num))
    nlinarith
  have hkL : k≤2*L^2 := by nlinarith
  have hks : k+s≤18*L^2 := by linarith
  have hL4 : L^2≤L^4*Real.log L := by
    calc
      L^2≤L^4 := pow_le_pow_right₀ hL1 (by norm_num)
      _≤_ := le_mul_of_one_le_right (by positivity) hl1
  have hkS : k+S≤258*L^4*Real.log L := by nlinarith
  have hcost : (k^2+k+2*s)*B≤192000000000*L^3 := by
    calc
      _≤(6000000000*L^2)*(32*L) := mul_le_mul hA hBup hB (by positivity)
      _=_ := by ring
  have hcoeff : (k+s)*(k+S)≤4644*L^6*Real.log L := by
    calc
      _≤(k+s)*(258*L^4*Real.log L) := mul_le_mul_of_nonneg_left hkS (by linarith)
      _≤(18*L^2)*(258*L^4*Real.log L) := mul_le_mul_of_nonneg_right hks (by positivity)
      _=_ := by ring
  have hnn : 0≤n := (by positivity : 0≤L^2*Real.log L).trans hn
  have hlower : 18576*L^3*Real.log L≤k*n/2 := by
    have h := mul_le_mul hk hn (by positivity : 0≤L^2*Real.log L) hk0
    nlinarith
  have hmain' : 18576*L^3*Real.log L≤192000000000*L^3+
      (4644*L^6*Real.log L)*m :=
    hlower.trans (hmain.trans (add_le_add hcost (mul_le_mul_of_nonneg_right hcoeff hm)))
  have hcost' : 192000000000*L^3≤9288*L^3*Real.log L := by
    have h := mul_le_mul_of_nonneg_left hlog (by positivity : 0≤L^3)
    nlinarith
  apply (div_le_iff₀ (show 0<L^3 by positivity)).mpr
  apply (mul_le_mul_iff_right₀ (show 0<4644*L^3*Real.log L by positivity)).mp
  nlinarith [hmain',hcost']

#print axioms mahler_amplified_parameter_budget
end AiMath.Littlewood
