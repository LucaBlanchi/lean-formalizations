module

public import AiMath.QuantumHammingInitialProfileGenerator
public import AiMath.QuantumHammingConsistencyThirdDerivatives

@[expose] public section

open scoped ContDiff
namespace AiMath.Quantum.Hamming
open Filter Topology
noncomputable section

private theorem smooth_deriv_at {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (deriv f) x :=
  hf.derivWithin (by simp)

theorem hasDerivAt_initialProfileGenerator {n b x : ℝ} {f : ℝ → ℝ}
    (hb : |b|<n-2*x) (hf : ContDiffAt ℝ ∞ f x) :
    HasDerivAt (initialProfileGenerator n b f)
      (-beta n b x*deriv (deriv f) x-
        (3/2:ℝ)*deriv (beta n b) x*deriv f x-
        deriv (deriv (beta n b)) x/2*f x) x := by
  have hr : 0<n-2*x := (abs_nonneg b).trans_lt hb
  have hB := (hasDerivAt_beta hr hb).differentiableAt.hasDerivAt
  have hB1 := (hasDerivAt_deriv_beta hr hb).differentiableAt.hasDerivAt
  have hF := (hf.differentiableAt (by simp)).hasDerivAt
  have hF1 := ((smooth_deriv_at hf).differentiableAt (by simp)).hasDerivAt
  have hh := (hB.neg.mul hF1).sub ((hB1.div_const 2).mul hF)
  convert hh using 1 <;> first | rfl | (dsimp only [Pi.neg_apply]; ring)

theorem initialProfileJet_two {n b x : ℝ} {f : ℝ → ℝ}
    (hb : |b|<n-2*x) (hf : ContDiffAt ℝ ∞ f x) :
    initialProfileJet n b f 2 x=
      (beta n b x)^2*deriv (deriv f) x+
        2*beta n b x*deriv (beta n b) x*deriv f x+
        ((deriv (beta n b) x)^2/4+
          beta n b x*deriv (deriv (beta n b)) x/2)*f x := by
  change -beta n b x*deriv (initialProfileGenerator n b f) x-
    deriv (beta n b) x/2*initialProfileGenerator n b f x=_
  rw [(hasDerivAt_initialProfileGenerator hb hf).deriv]
  unfold initialProfileGenerator
  ring

theorem hasDerivAt_initialProfileJet_two {n b x : ℝ} {f : ℝ → ℝ}
    (hb : |b|<n-2*x) (hf : ContDiff ℝ ∞ f) :
    HasDerivAt (initialProfileJet n b f 2)
      ((beta n b x)^2*deriv (deriv (deriv f)) x+
        4*beta n b x*deriv (beta n b) x*deriv (deriv f) x+
        ((9/4:ℝ)*(deriv (beta n b) x)^2+
          (5/2:ℝ)*beta n b x*deriv (deriv (beta n b)) x)*deriv f x+
        (deriv (beta n b) x*deriv (deriv (beta n b)) x+
          beta n b x*deriv (deriv (deriv (beta n b))) x/2)*f x) x := by
  have hr : 0<n-2*x := (abs_nonneg b).trans_lt hb
  have hB := (hasDerivAt_beta hr hb).differentiableAt.hasDerivAt
  have hB1 := (hasDerivAt_deriv_beta hr hb).differentiableAt.hasDerivAt
  have hB2 := (hasDerivAt_deriv_two_beta hr hb).differentiableAt.hasDerivAt
  have hF : HasDerivAt f (deriv f x) x :=
    (hf.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hF1 : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    ((smooth_deriv_at hf.contDiffAt).differentiableAt (by simp)).hasDerivAt
  have hF2 : HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) x) x :=
    ((smooth_deriv_at (smooth_deriv_at hf.contDiffAt)).differentiableAt
      (by simp)).hasDerivAt
  have h1 := (hB.pow 2).mul hF2
  have h2 := (((hB.const_mul 2).mul hB1).mul hF1)
  have h3 := (((hB1.pow 2).div_const 4).add ((hB.mul hB2).div_const 2)).mul hF
  have hh := (h1.add h2).add h3
  have hc : Continuous (fun z : ℝ => n-2*z) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have heq : initialProfileJet n b f 2 =ᶠ[𝓝 x]
      (fun z => (beta n b z)^2*deriv (deriv f) z+
        2*beta n b z*deriv (beta n b) z*deriv f z+
        ((deriv (beta n b) z)^2/4+
          beta n b z*deriv (deriv (beta n b)) z/2)*f z) := by
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hb] with z hz
    exact initialProfileJet_two hz hf.contDiffAt
  have h := hh.congr_of_eventuallyEq heq
  convert h using 1 <;>
    first | rfl | (dsimp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.div_apply]; ring)

theorem initialProfileJet_three {n b x : ℝ} {f : ℝ → ℝ}
    (hb : |b|<n-2*x) (hf : ContDiff ℝ ∞ f) :
    initialProfileJet n b f 3 x=
      -(beta n b x)^3*deriv (deriv (deriv f)) x-
        (9/2:ℝ)*(beta n b x)^2*deriv (beta n b) x*deriv (deriv f) x-
        ((13/4:ℝ)*beta n b x*(deriv (beta n b) x)^2+
          (5/2:ℝ)*(beta n b x)^2*deriv (deriv (beta n b)) x)*deriv f x-
        ((deriv (beta n b) x)^3/8+
          (5/4:ℝ)*beta n b x*deriv (beta n b) x*deriv (deriv (beta n b)) x+
          (beta n b x)^2*deriv (deriv (deriv (beta n b))) x/2)*f x := by
  change -beta n b x*deriv (initialProfileJet n b f 2) x-
    deriv (beta n b) x/2*initialProfileJet n b f 2 x=_
  rw [(hasDerivAt_initialProfileJet_two hb hf).deriv,initialProfileJet_two hb hf.contDiffAt]
  ring

#print axioms initialProfileJet_two
#print axioms initialProfileJet_three
end
end AiMath.Quantum.Hamming
