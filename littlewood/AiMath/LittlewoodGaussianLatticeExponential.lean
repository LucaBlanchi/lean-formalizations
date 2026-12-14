module

public import AiMath.LittlewoodGaussianParityError
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace AiMath.Littlewood
open MeasureTheory

/-- The main term is literally one half of the Gaussian integral. -/
theorem gaussianParityTheta_integral_error {a : ℝ} (ha : 0<a) (hsmall : 4*a≤Real.pi^2) (b : Bool) :
    |gaussianParityTheta a b-(∫ x : ℝ,Real.exp (-a*x^2))/2|≤
      6*Real.sqrt (Real.pi/a)*Real.exp (-(Real.pi^2/(4*a))) := by
  rw [integral_gaussian]
  exact gaussianParityTheta_error ha hsmall b

/-- Exponential error on both spacing-two grids, with the variance scale
growing like x. The constants depend only on K, not on the parity. -/
theorem gaussian_lattice_exponential_error {K : ℝ} (hK : 0<K) :
    ∃ C c X₀ : ℝ,0<C ∧ 0<c ∧ 0<X₀ ∧ ∀ x : ℝ,X₀≤x → ∀ b : Bool,
      |gaussianParityTheta (K/x) b-(∫ t : ℝ,Real.exp (-(K/x)*t^2))/2|≤
        C*Real.exp (-c*x) := by
  let c := Real.pi^2/(8*K)
  let s := Real.sqrt (Real.pi/K)
  let C := 6*s*(1+1/c)
  have hc : 0<c := by dsimp [c]; positivity
  have hs : 0<s := by dsimp [s]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,c,1+4*K,hC,hc,by positivity,?_⟩
  intro x hx b
  have hx0 : 0<x := by linarith
  have ha : 0<K/x := div_pos hK hx0
  have hp : (1:ℝ)≤Real.pi^2 := by nlinarith [Real.pi_gt_three]
  have hsmall : 4*(K/x)≤Real.pi^2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hx0).mpr
    nlinarith [mul_le_mul_of_nonneg_right hp hx0.le]
  have hh := gaussianParityTheta_integral_error ha hsmall b
  have hpref : Real.sqrt (Real.pi/(K/x))=s*Real.sqrt x := by
    have he : Real.pi/(K/x)=(Real.pi/K)*x := by field_simp <;> ring
    rw [he,Real.sqrt_mul (div_nonneg Real.pi_pos.le hK.le)]
  have hroot : Real.sqrt x≤x+1 := (Real.sqrt_le_iff).mpr ⟨by linarith,by nlinarith⟩
  have hex : x+1≤(1+1/c)*Real.exp (c*x) := by
    have he1 : 1≤Real.exp (c*x) := Real.one_le_exp_iff.mpr (mul_nonneg hc.le hx0.le)
    have he2 : c*x≤Real.exp (c*x) := by linarith [Real.add_one_le_exp (c*x)]
    have he3 : x≤Real.exp (c*x)/c := (le_div_iff₀ hc).mpr (by nlinarith only [he2])
    calc
      _ ≤ Real.exp (c*x)/c+Real.exp (c*x) := add_le_add he3 he1
      _ = _ := by ring
  have hedual : Real.pi^2/(4*(K/x))=2*c*x := by dsimp [c]; field_simp <;> ring
  rw [hpref,hedual] at hh
  calc
    _ ≤ 6*(s*Real.sqrt x)*Real.exp (-(2*c*x)) := hh
    _ ≤ 6*(s*(x+1))*Real.exp (-(2*c*x)) :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hroot hs.le]) (Real.exp_pos _).le
    _ ≤ 6*(s*((1+1/c)*Real.exp (c*x)))*Real.exp (-(2*c*x)) :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hex hs.le]) (Real.exp_pos _).le
    _ = _ := by
      calc
        _ = C*(Real.exp (c*x)*Real.exp (-(2*c*x))) := by dsimp [C]; ring
        _ = C*Real.exp (c*x-(2*c*x)) := by rw [← Real.exp_add]; rfl
        _ = _ := by congr 2; ring

#print axioms gaussian_lattice_exponential_error
end AiMath.Littlewood
