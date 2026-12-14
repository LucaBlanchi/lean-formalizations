module

public import AiMath.LittlewoodGaussianParity

@[expose] public section

namespace AiMath.Littlewood

theorem gaussianTheta_poisson_error_simple {a : ℝ} (ha : 0<a) (hsmall : a≤Real.pi^2) :
    |gaussianTheta a-Real.sqrt (Real.pi/a)|≤
      4*Real.sqrt (Real.pi/a)*Real.exp (-(Real.pi^2/a)) := by
  have hd : 1≤Real.pi^2/a := (le_div_iff₀ ha).mpr (by simpa using hsmall)
  have he2 : (2:ℝ)≤Real.exp (Real.pi^2/a) := by
    have hh := Real.add_one_le_exp (Real.pi^2/a)
    linarith
  have hq : Real.exp (-(Real.pi^2/a))≤1/2 := by
    rw [Real.exp_neg]
    have hh := (inv_le_inv₀ (Real.exp_pos (Real.pi^2/a)) (by norm_num : (0:ℝ)<2)).mpr he2
    simpa using hh
  have hq0 : 0≤Real.exp (-(Real.pi^2/a)) := (Real.exp_pos _).le
  have hden : 0<1-Real.exp (-(Real.pi^2/a)) := by linarith
  have hratio : 2*Real.exp (-(Real.pi^2/a))/(1-Real.exp (-(Real.pi^2/a)))≤
      4*Real.exp (-(Real.pi^2/a)) := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  apply (gaussianTheta_poisson_error ha).trans
  have hh := mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg (Real.pi/a))
  nlinarith only [hh]

theorem gaussian_prefactor_four {a : ℝ} (ha : 0<a) :
    Real.sqrt (Real.pi/(4*a))=Real.sqrt (Real.pi/a)/2 := by
  have he : Real.pi/(4*a)=(Real.pi/a)/4 := by ring
  rw [he,Real.sqrt_div (div_nonneg Real.pi_pos.le ha.le)]
  norm_num

/-- Both parity lattices have the same integral main term and exponentially
small error, uniformly in the choice of parity. -/
theorem gaussianParityTheta_error {a : ℝ} (ha : 0<a) (hsmall : 4*a≤Real.pi^2) (b : Bool) :
    |gaussianParityTheta a b-Real.sqrt (Real.pi/a)/2|≤
      6*Real.sqrt (Real.pi/a)*Real.exp (-(Real.pi^2/(4*a))) := by
  let s := Real.sqrt (Real.pi/a)
  let q := Real.exp (-(Real.pi^2/(4*a)))
  have hs : 0≤s := Real.sqrt_nonneg _
  have hq : 0≤q := (Real.exp_pos _).le
  have heven : |gaussianTheta (4*a)-s/2|≤2*s*q := by
    have hh := gaussianTheta_poisson_error_simple (show 0<4*a by positivity) hsmall
    rw [gaussian_prefactor_four ha] at hh
    dsimp [s,q]
    nlinarith only [hh]
  cases b
  · rw [gaussianParityTheta_false]
    change |gaussianTheta (4*a)-s/2|≤6*s*q
    nlinarith [mul_nonneg hs hq]
  · have hall : |gaussianTheta a-s|≤4*s*q := by
      have hh := gaussianTheta_poisson_error_simple ha (by linarith)
      have hdual : Real.pi^2/(4*a)≤Real.pi^2/a := by
        apply (div_le_div_iff₀ (by positivity) ha).mpr
        nlinarith [sq_nonneg Real.pi]
      have hmono := Real.exp_le_exp.mpr (neg_le_neg hdual)
      have hmul := mul_le_mul_of_nonneg_left hmono (show 0≤4*s by positivity)
      exact hh.trans hmul
    have hsplit := gaussianTheta_parity_split ha
    rw [gaussianParityTheta_false] at hsplit
    have hid : gaussianParityTheta a true-s/2=(gaussianTheta a-s)-(gaussianTheta (4*a)-s/2) := by
      linarith
    change |gaussianParityTheta a true-s/2|≤6*s*q
    rw [hid]
    calc
      _ ≤ |gaussianTheta a-s|+|gaussianTheta (4*a)-s/2| := abs_sub _ _
      _ ≤ 4*s*q+2*s*q := add_le_add hall heven
      _ = _ := by ring

#print axioms gaussianParityTheta_error
end AiMath.Littlewood
