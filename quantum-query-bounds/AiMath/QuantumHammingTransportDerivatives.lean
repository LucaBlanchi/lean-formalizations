module

public import AiMath.QuantumHammingTransportAmplitude
public import AiMath.QuantumHammingTransportComposition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

set_option maxHeartbeats 600000
open scoped ContDiff
namespace AiMath.Quantum.Hamming
noncomputable section

private theorem product_second {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun y => f y*g y)) x =
      deriv (deriv f) x*g x+2*deriv f x*deriv g x+f x*deriv (deriv g) x := by
  have hh := iteratedDeriv_mul hf hg
  norm_num [Finset.sum_range_succ,iteratedDeriv_succ,iteratedDeriv_zero] at hh
  convert hh using 1 <;> first | rfl | ring

private theorem product_third {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x) :
    deriv (deriv (deriv (fun y => f y*g y))) x =
      deriv (deriv (deriv f)) x*g x +
      3*deriv (deriv f) x*deriv g x +
      3*deriv f x*deriv (deriv g) x + f x*deriv (deriv (deriv g)) x := by
  have hh := iteratedDeriv_mul hf hg
  norm_num [Finset.sum_range_succ,iteratedDeriv_succ,iteratedDeriv_zero] at hh
  convert hh using 1 <;> first | rfl | ring

private theorem profile_factorization {n b t : ℝ} {F : ℝ → ℝ} :
    transportProfile n b F t = fun x => transportBase n b F t x*transportAmplitude n b x := by
  funext x
  simp [transportProfile,transportBase,transportCoordinate,transportAmplitude,div_eq_mul_inv]

/-- Actual second derivative of the scalar packet, with no supplied jet. -/
theorem transportProfile_deriv_two_formula {n b t x : ℝ} {F : ℝ → ℝ}
    (hr : 0<n-2*x) (hb : |b|<n-2*x) (hF : ContDiff ℝ ∞ F) :
    deriv (deriv (transportProfile n b F t)) x =
      (deriv (deriv F) (transportCoordinate n b t x) +
        2*deriv (beta n b) x*deriv F (transportCoordinate n b t x) +
        (3*(deriv (beta n b) x)^2/4-beta n b x*deriv (deriv (beta n b)) x/2)*
          F (transportCoordinate n b t x)) /
      ((beta n b x)^2*Real.sqrt (beta n b x)) := by
  have hp := beta_pos hr hb
  have hG : ContDiffAt ℝ 2 (transportBase n b F t) x :=
    (contDiffAt_transportBase hb hF).of_le (by simp)
  have hA : ContDiffAt ℝ 2 (transportAmplitude n b) x :=
    (contDiffAt_transportAmplitude hr hb).of_le (by simp)
  rw [profile_factorization,product_second hG hA,
    (hasDerivAt_deriv_transportBase hr hb hF).deriv,
    (hasDerivAt_transportBase hb hF).deriv,
    (hasDerivAt_deriv_transportAmplitude hr hb).deriv,
    (hasDerivAt_transportAmplitude hr hb).deriv]
  dsimp [transportBase,transportAmplitude]
  field_simp [hp.ne',(Real.sqrt_pos.2 hp).ne'] <;> ring

/-- Actual third derivative, needed for the uniform spatial/time remainders. -/
theorem transportProfile_deriv_three_formula {n b t x : ℝ} {F : ℝ → ℝ}
    (hr : 0<n-2*x) (hb : |b|<n-2*x) (hF : ContDiff ℝ ∞ F) :
    deriv (deriv (deriv (transportProfile n b F t))) x =
      (-deriv (deriv (deriv F)) (transportCoordinate n b t x) -
        9*deriv (beta n b) x/2*deriv (deriv F) (transportCoordinate n b t x) +
        (5*beta n b x*deriv (deriv (beta n b)) x/2-23*(deriv (beta n b) x)^2/4)*
          deriv F (transportCoordinate n b t x) +
        (-(beta n b x)^2*deriv (deriv (deriv (beta n b))) x/2 +
          9*beta n b x*deriv (beta n b) x*deriv (deriv (beta n b)) x/4 -
          15*(deriv (beta n b) x)^3/8)*F (transportCoordinate n b t x)) /
      ((beta n b x)^3*Real.sqrt (beta n b x)) := by
  have hp := beta_pos hr hb
  have hG : ContDiffAt ℝ 3 (transportBase n b F t) x :=
    (contDiffAt_transportBase hb hF).of_le (by simp)
  have hA : ContDiffAt ℝ 3 (transportAmplitude n b) x :=
    (contDiffAt_transportAmplitude hr hb).of_le (by simp)
  rw [profile_factorization,product_third hG hA,
    (hasDerivAt_deriv_two_transportBase hr hb hF).deriv,
    (hasDerivAt_deriv_transportBase hr hb hF).deriv,
    (hasDerivAt_transportBase hb hF).deriv,
    (hasDerivAt_deriv_two_transportAmplitude hr hb).deriv,
    (hasDerivAt_deriv_transportAmplitude hr hb).deriv,
    (hasDerivAt_transportAmplitude hr hb).deriv]
  dsimp [transportBase,transportAmplitude]
  field_simp [hp.ne',(Real.sqrt_pos.2 hp).ne'] <;> ring

#print axioms transportProfile_deriv_two_formula
#print axioms transportProfile_deriv_three_formula
end
end AiMath.Quantum.Hamming
