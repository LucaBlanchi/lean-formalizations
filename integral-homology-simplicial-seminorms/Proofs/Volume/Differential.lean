module
public import Proofs.Volume.Derivative
public import Proofs.Volume.Remove
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

variable {f g : ℝ → ℂ} {x : ℝ} {a b : ℂ}

lemma rate_cont (hf : AnalyticAt ℝ f x) (h : f x ≠ 0) (k : 1-f x ≠ 0) :
    ContinuousAt (fun t => rate (f t) (deriv f t)) x := by
  have hc := hf.continuousAt
  have hg := hf.deriv.continuousAt
  have he : ContinuousAt (fun t => 1-f t) x := continuousAt_const.sub hc
  exact ((hc.norm.log (norm_ne_zero_iff.mpr h)).mul
    (Complex.continuous_im.continuousAt.comp (hg.neg.div he k))).sub
      ((he.norm.log (norm_ne_zero_iff.mpr k)).mul
        (Complex.continuous_im.continuousAt.comp (hg.div hc h)))

lemma d_shape (hf : AnalyticAt ℝ f x) (h : f x ≠ 0) (k : 1-f x ≠ 0) :
    HasDerivAt (fun t => D (f t)) (rate (f x) (deriv f x)) x := by
  have im : AnalyticAt ℝ (fun t => (f t).im) x :=
    (Complex.imCLM.analyticAt _).comp hf
  rcases im.eventually_eq_zero_or_eventually_ne_zero with he|he
  · have h₀ : (f x).im = 0 := he.self_of_nhds
    have him : (deriv f x).im = 0 := by
      have u : HasDerivAt (fun t => (f t).im) ((deriv f x).im) x :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ hf.differentiableAt.hasDerivAt
      exact u.unique ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq he)
    rw [show rate (f x) (deriv f x) = 0 by simp [rate,Complex.div_im,h₀,him]]
    exact (hasDerivAt_const _ _).congr_of_eventuallyEq (he.mono (fun _ hx => D_zero hx))
  refine remove_point ((D_cont h k).comp hf.continuousAt) (rate_cont hf h k) ?_
  filter_upwards [he,hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with t ht hu
  exact d_nonreal hu.differentiableAt.hasDerivAt ht

end ZeroSeminorm.Vol
