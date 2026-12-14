module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

/-- The bias-dependent width controls the clearance-integral terms uniformly
in the bias; it is not assumed to be merely L times the cube root of n. -/
theorem biasScale_ratio {L ell d : ℝ} (hL : 0<L) (hd : 0≤d)
    (hell : L*Real.sqrt d≤ell) (hellpos : 0<ell) : d/ell^2≤1/L^2 := by
  apply (div_le_div_iff₀ (sq_pos_of_pos hellpos) (sq_pos_of_pos hL)).2
  have hs := Real.sq_sqrt hd
  have hsq := mul_self_le_mul_self (show 0≤L*Real.sqrt d by positivity) hell
  nlinarith only [hs,hsq]

theorem biasScale_squared_ratio {L ell d : ℝ} (hL : 0<L) (hd : 0≤d)
    (hell : L*Real.sqrt d≤ell) (hellpos : 0<ell) : d^2/ell^4≤1/L^4 := by
  have hh := biasScale_ratio hL hd hell hellpos
  have hsq := mul_self_le_mul_self (show 0≤d/ell^2 by positivity) hh
  convert hsq using 1 <;> ring

theorem cubeScale_ratio {L ell s : ℝ} (hL : 0<L) (hs : 0<s)
    (hell : L*s≤ell) : s^3/ell^3≤1/L^3 := by
  have hellpos : 0<ell := (mul_pos hL hs).trans_le hell
  apply (div_le_div_iff₀ (pow_pos hellpos 3) (pow_pos hL 3)).2
  have hh : (L*s)^3≤ell^3 := by gcongr
  nlinarith only [hh]

/-- Algebraic uniformity of the already integrated error bound. The remaining
logarithmic term vanishes with n after L is fixed. -/
theorem errorScale_uniform {L ell s d n : ℝ} (hL : 1≤L) (hs : 0<s)
    (hd : 0≤d) (hn : n=s^3) (hells : L*s≤ell)
    (helld : L*Real.sqrt d≤ell) :
    n/ell^3+Real.log n/ell+4*d^2/ell^4+4*d/ell^2+4/ell ≤
      9/L^2+(Real.log n+4)/ell := by
  have hLp : 0<L := by linarith
  have hellpos : 0<ell := (mul_pos hLp hs).trans_le hells
  have hc := cubeScale_ratio hLp hs hells
  have hd1 := biasScale_ratio hLp hd helld hellpos
  have hd2 := biasScale_squared_ratio hLp hd helld hellpos
  have h3 : 1/L^3≤1/L^2 := by
    apply one_div_le_one_div_of_le (sq_pos_of_pos hLp)
    nlinarith [sq_nonneg L]
  have h4 : 1/L^4≤1/L^2 := by
    apply one_div_le_one_div_of_le (sq_pos_of_pos hLp)
    have hL2 : 1≤L^2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hL2) (sq_nonneg L)]
  rw [←hn] at hc
  have h1 := hc.trans h3
  have h2 := hd2.trans h4
  have he : (Real.log n+4)/ell=Real.log n/ell+4/ell := by ring
  rw [he]
  linear_combination h1+4*h2+4*hd1

#print axioms errorScale_uniform
end
end AiMath.Quantum.Hamming
