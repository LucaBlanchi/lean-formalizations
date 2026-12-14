module

public import AiMath.QuantumHammingTransportCoordinate
public import AiMath.QuantumHammingConsistencySmooth
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

set_option maxHeartbeats 600000
open scoped ContDiff
namespace AiMath.Quantum.Hamming
open Filter Topology
noncomputable section

def transportBase (n b : ℝ) (F : ℝ → ℝ) (t x : ℝ) : ℝ :=
  F (transportCoordinate n b t x)

private theorem smooth_deriv {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (deriv F) := by
  apply ContDiff.deriv'
  simpa using hF

private theorem smooth_hasDerivAt {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (z : ℝ) :
    HasDerivAt F (deriv F z) z :=
  (hF.differentiable (by simp) z).hasDerivAt

private theorem interior_nhds {n b x : ℝ} (hb : |b|<n-2*x) :
    ∀ᶠ y : ℝ in 𝓝 x, 0<n-2*y ∧ |b|<n-2*y := by
  have hc : Continuous (fun y : ℝ => n-2*y) := continuous_const.sub (continuous_const.mul continuous_id)
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hb] with y hy
  exact ⟨(abs_nonneg b).trans_lt hy,hy⟩

theorem contDiffAt_transportBase {n b t x : ℝ} {F : ℝ → ℝ}
    (hb : |b|<n-2*x) (hF : ContDiff ℝ ∞ F) :
    ContDiffAt ℝ ∞ (transportBase n b F t) x :=
  hF.contDiffAt.comp x ((contDiffAt_transportCoordinate hb).of_le (by simp))

theorem hasDerivAt_transportBase {n b t x : ℝ} {F : ℝ → ℝ}
    (hb : |b|<n-2*x) (hF : ContDiff ℝ ∞ F) :
    HasDerivAt (transportBase n b F t)
      (-deriv F (transportCoordinate n b t x)/beta n b x) x := by
  have h := (smooth_hasDerivAt hF _).comp x (hasDerivAt_transportCoordinate (t:=t) hb)
  convert h using 1
  · rfl
  · change -(deriv F (transportCoordinate n b t x))/beta n b x =
      deriv F (transportCoordinate n b t x)*(-(1/beta n b x))
    exact (neg_div _ _).trans
      ((congrArg (fun z : ℝ => -z) (mul_one_div _ _).symm).trans (mul_neg _ _).symm)

theorem hasDerivAt_deriv_transportBase {n b t x : ℝ} {F : ℝ → ℝ}
    (hr : 0<n-2*x) (hb : |b|<n-2*x) (hF : ContDiff ℝ ∞ F) :
    HasDerivAt (deriv (transportBase n b F t))
      ((deriv (deriv F) (transportCoordinate n b t x) +
          deriv F (transportCoordinate n b t x)*deriv (beta n b) x)/(beta n b x)^2) x := by
  have hp := beta_pos hr hb
  have hB := (hasDerivAt_beta hr hb).differentiableAt.hasDerivAt
  have hF1 := smooth_deriv hF
  have hc := (smooth_hasDerivAt hF1 _).comp x (hasDerivAt_transportCoordinate (t:=t) hb)
  have hh := hc.neg.div hB hp.ne'
  have heq : deriv (transportBase n b F t) =ᶠ[𝓝 x]
      (fun y => -deriv F (transportCoordinate n b t y)/beta n b y) := by
    filter_upwards [interior_nhds hb] with y hy
    exact (hasDerivAt_transportBase hy.2 hF).deriv
  have h := hh.congr_of_eventuallyEq heq
  convert h using 1
  · try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Function.comp_apply]
    field_simp [hp.ne'] <;> ring

theorem hasDerivAt_deriv_two_transportBase {n b t x : ℝ} {F : ℝ → ℝ}
    (hr : 0<n-2*x) (hb : |b|<n-2*x) (hF : ContDiff ℝ ∞ F) :
    HasDerivAt (deriv (deriv (transportBase n b F t)))
      (-deriv (deriv (deriv F)) (transportCoordinate n b t x)/(beta n b x)^3 -
        3*deriv (deriv F) (transportCoordinate n b t x)*deriv (beta n b) x/(beta n b x)^3 +
        deriv F (transportCoordinate n b t x) *
          (deriv (deriv (beta n b)) x/(beta n b x)^2-
            2*(deriv (beta n b) x)^2/(beta n b x)^3)) x := by
  have hp := beta_pos hr hb
  have hB := (hasDerivAt_beta hr hb).differentiableAt.hasDerivAt
  have hB1 := (hasDerivAt_deriv_beta hr hb).differentiableAt.hasDerivAt
  have hF1 := smooth_deriv hF
  have hF2 := smooth_deriv hF1
  have hc1 := (smooth_hasDerivAt hF1 _).comp x (hasDerivAt_transportCoordinate (t:=t) hb)
  have hc2 := (smooth_hasDerivAt hF2 _).comp x (hasDerivAt_transportCoordinate (t:=t) hb)
  have hh := (hc2.add (hc1.mul hB1)).div (hB.pow 2) (pow_ne_zero 2 hp.ne')
  have heq : deriv (deriv (transportBase n b F t)) =ᶠ[𝓝 x]
      (fun y => (deriv (deriv F) (transportCoordinate n b t y) +
        deriv F (transportCoordinate n b t y)*deriv (beta n b) y)/(beta n b y)^2) := by
    filter_upwards [interior_nhds hb] with y hy
    exact (hasDerivAt_deriv_transportBase hy.1 hy.2 hF).deriv
  have h := hh.congr_of_eventuallyEq heq
  convert h using 1
  · try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Function.comp_apply]
    field_simp [hp.ne'] <;> ring

#print axioms hasDerivAt_transportBase
#print axioms hasDerivAt_deriv_transportBase
#print axioms hasDerivAt_deriv_two_transportBase
end
end AiMath.Quantum.Hamming
