module

public import AiMath.QuantumHammingRadialScalar
public import AiMath.QuantumHammingCoefficients

@[expose] public section

namespace AiMath.Quantum.Hamming

 theorem radialMu_eq_analytic (n j : ℕ) (x : Cube n)
    (hj : j≤min (colorSet x false).card (colorSet x true).card) :
    radialMu n j x=mu (n:ℝ) (radialBias x) (j:ℝ) := by
  simp only [radialMu,mu,Nat.cast_sub (radial_twice_size_le x hj),Nat.cast_mul,Nat.cast_ofNat]

/-- The coefficient obtained by actual matching normalization equals the
analytic square root; the equality uses the proved Lambda recurrence. -/
theorem radialBeta_eq_analytic (n j : ℕ) (x : Cube n)
    (hj : j<min (colorSet x false).card (colorSet x true).card) :
    radialBeta n j x=beta (n:ℝ) (radialBias x) (j:ℝ) := by
  have hunit:=radialMu_sq_add_beta_sq n j x hj
  have hp:=radialBeta_pos n j x hj
  calc
    _ = Real.sqrt ((radialBeta n j x)^2) := (Real.sqrt_sq hp.le).symm
    _ = Real.sqrt (1-(radialMu n j x)^2) := by congr 1;linarith
    _ = _ := by simp only [beta,radialMu_eq_analytic n j x hj.le]

#print axioms radialBeta_eq_analytic
end AiMath.Quantum.Hamming
