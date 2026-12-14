module

public import AiMath.QuantumHammingCoefficients
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

namespace AiMath.Quantum.Hamming

/-- The first derivative is taken with respect to the actual position,
holding the input size and signed bias fixed. -/
theorem hasDerivAt_mu {n b x : ℝ} (hr : n-2*x ≠ 0) :
    HasDerivAt (mu n b) (2*b/(n-2*x)^2) x := by
  have hd : HasDerivAt (fun y : ℝ => n-2*y) (-2) x := by
    convert (hasDerivAt_const x n).sub ((hasDerivAt_id x).const_mul 2) using 1
    · ext y; simp [mul_comm]
    · ring
  have h := (hasDerivAt_const x b).div hd hr
  convert h using 1 <;> first | rfl | ring

/-- No differentiation of sqrt at a zero is used: the input lies strictly
inside the walk interval, where the square-root argument is positive. -/
theorem hasDerivAt_beta {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    HasDerivAt (beta n b)
      (-mu n b x*(2*b/(n-2*x)^2)/beta n b x) x := by
  have hm := hasDerivAt_mu (n:=n) (b:=b) hr.ne'
  have ha := (hasDerivAt_const x (1:ℝ)).sub (hm.pow 2)
  have hs := ha.sqrt (one_sub_mu_sq_pos hr hb).ne'
  simp only [Pi.sub_apply,Pi.pow_apply] at hs
  convert hs using 1 <;> first | rfl | (dsimp only [beta]; ring)

/-- The exact derivative of the remaining-time coordinate g(q). -/
theorem hasDerivAt_remainingTime {d q : ℝ} (hd : 0≤d) (hq : 0<q) :
    HasDerivAt (fun y : ℝ => Real.sqrt (y*(y+d)))
      ((2*q+d)/(2*Real.sqrt (q*(q+d)))) q := by
  have ha := (hasDerivAt_id q).mul ((hasDerivAt_id q).add_const d)
  have hs := ha.sqrt (by positivity : q*(q+d) ≠ 0)
  simp only [Pi.mul_apply,id_eq] at hs
  convert hs using 1 <;> first | rfl | ring

#print axioms hasDerivAt_mu
#print axioms hasDerivAt_beta
#print axioms hasDerivAt_remainingTime

end AiMath.Quantum.Hamming
