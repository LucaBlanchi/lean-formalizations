module

public import AiMath.LittlewoodBinomialLogError
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

namespace AiMath.Littlewood

noncomputable def binomialGaussianApprox (M u : ℝ) : ℝ :=
  Real.sqrt (2/(Real.pi*M))*Real.exp (-M*u^2/2)

/-- Finite relative-error estimate before specializing the central window. -/
theorem binomial_point_mass_relative_error (k l : ℕ) (hk : 0<k) (hl : 0<l) (u : ℝ)
    (hkparam : (k:ℝ)=((k+l:ℕ):ℝ)*(1-u)/2)
    (hlparam : (l:ℝ)=((k+l:ℕ):ℝ)*(1+u)/2) (hu : |u|≤1/2)
    (hsmall : 4*(1/((k+l:ℕ):ℝ)+((k+l:ℕ):ℝ)*u^4)≤1) :
    |binomialPointMass (k+l) k/binomialGaussianApprox ((k+l:ℕ):ℝ) u-1|≤
      8*(1/((k+l:ℕ):ℝ)+((k+l:ℕ):ℝ)*u^4) := by
  let M := ((k+l:ℕ):ℝ)
  let G := binomialGaussianApprox M u
  let E := Real.log (binomialPointMass (k+l) k)-Real.log G
  have hM : 0<M := by dsimp [M]; positivity
  have hG : 0<G := by dsimp [G,binomialGaussianApprox]; positivity
  have hmass : 0<binomialPointMass (k+l) k := by
    dsimp [binomialPointMass]
    apply div_pos _ (by positivity)
    exact_mod_cast Nat.choose_pos (Nat.le_add_right k l)
  have hlogG : Real.log G=Real.log (Real.sqrt (2/(Real.pi*M)))-M*u^2/2 := by
    dsimp [G,binomialGaussianApprox]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp]
    ring
  have hE : |E|≤4*(1/M+M*u^4) := by
    dsimp [E]
    rw [hlogG]
    exact binomial_point_mass_log_error k l hk hl u hkparam hlparam hu
  have hE1 : |E|≤1 := hE.trans hsmall
  have heexp : Real.exp E=binomialPointMass (k+l) k/G := by
    dsimp [E]
    rw [Real.exp_sub,Real.exp_log hmass,Real.exp_log hG]
  have hh := Real.abs_exp_sub_one_le hE1
  rw [heexp] at hh
  change |binomialPointMass (k+l) k/G-1|≤8*(1/M+M*u^4)
  linarith

#print axioms binomial_point_mass_relative_error
end AiMath.Littlewood
