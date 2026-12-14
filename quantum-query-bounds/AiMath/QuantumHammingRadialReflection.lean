module

public import AiMath.QuantumHammingRadialForward

@[expose] public section

namespace AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

/-- The second reflection column follows from the actual sampler involution
and the first column. It is not independently assumed. -/
theorem matchingPhysicalSampler_radial_backward (n j : ℕ) (x : Cube n)
    (hj : j<min (colorSet x false).card (colorSet x true).card) :
    matchingPhysicalSampler n x (matchingRadialPhysicalState n (j+1) x false)=
      (radialBeta n j x:ℂ) •matchingRadialPhysicalState n j x true-
      (radialMu n j x:ℂ) •matchingRadialPhysicalState n (j+1) x false := by
  let u:=matchingRadialPhysicalState n j x true
  let d:=matchingRadialPhysicalState n (j+1) x false
  let a : ℂ:=(radialMu n j x:ℂ)
  let b : ℂ:=(radialBeta n j x:ℂ)
  have hf : matchingPhysicalSampler n x u=a •u+b •d:=matchingPhysicalSampler_radial_forward n j x hj
  have hi:=congrArg (matchingPhysicalSampler n x) hf
  rw [matchingPhysicalSampler_involutive,matchingPhysicalSampler_add,
    matchingPhysicalSampler_smul,matchingPhysicalSampler_smul] at hi
  have he : b •matchingPhysicalSampler n x d=u-a •matchingPhysicalSampler n x u := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using hi.symm
  have hu : (1:ℂ)-a*a=b*b := by
    have hr : (1:ℝ)-(radialMu n j x)*(radialMu n j x)=
        (radialBeta n j x)*(radialBeta n j x) := by
      nlinarith [radialMu_sq_add_beta_sq n j x hj]
    dsimp [a,b]
    exact_mod_cast hr
  have hb : b≠0:=Complex.ofReal_ne_zero.mpr (radialBeta_pos n j x hj).ne'
  have he' : b •matchingPhysicalSampler n x d=b •(b •u-a •d) := by
    calc
      _ = u-a •(a •u+b •d) := by rw [he,hf]
      _ = ((1:ℂ)-a*a) •u-(a*b) •d := by
        simp only [smul_add,smul_smul,sub_smul,one_smul]
        abel
      _ = (b*b) •u-(b*a) •d := by rw [hu,mul_comm a b]
      _ = _ := by rw [smul_sub,smul_smul,smul_smul]
  exact (smul_right_inj hb).mp he'

#print axioms matchingPhysicalSampler_radial_backward
end AiMath.Quantum.Hamming
