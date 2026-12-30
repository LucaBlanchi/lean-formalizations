module
public import Proofs.Volume.Differential

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

variable {f g : ℝ → ℂ} {x : ℝ} {a b : ℂ}

def jet (f : ℝ → ℂ) (x : ℝ) : ℝ × ℝ :=
  (log ‖f x‖, (deriv f x / f x).im)

def area (u v : ℝ × ℝ) := u.1*v.2 - v.1*u.2

structure Good (f : ℝ → ℂ) (x : ℝ) : Prop where
  smooth : AnalyticAt ℝ f x
  regular : f x ≠ 0

lemma Good.mul (hf : Good f x) (hg : Good g x) :
    Good (f*g) x := ⟨hf.smooth.mul hg.smooth,mul_ne_zero hf.regular hg.regular⟩

lemma Good.div (hf : Good f x) (hg : Good g x) :
    Good (f/g) x := ⟨hf.smooth.div hg.smooth hg.regular,div_ne_zero hf.regular hg.regular⟩

lemma Good.jet_mul (hf : Good f x) (hg : Good g x) :
    jet (f*g) x = jet f x + jet g x := by
  have h := hf.regular
  have k := hg.regular
  have e : (deriv f x * g x + f x * deriv g x) / (f x * g x) =
      deriv f x / f x + deriv g x / g x := by field_simp
  ext <;> simp only [jet,Pi.mul_apply,Prod.fst_add,Prod.snd_add]
  · rw [norm_mul,log_mul (by positivity) (by positivity)]
  rw [deriv_mul hf.smooth.differentiableAt hg.smooth.differentiableAt,e,Complex.add_im]

lemma Good.jet_div (hf : Good f x) (hg : Good g x) :
    jet (f/g) x = jet f x - jet g x := by
  have h := hf.regular
  have k := hg.regular
  have e : ((deriv f x * g x - f x * deriv g x) / g x ^ 2) / (f x / g x) =
      deriv f x / f x - deriv g x / g x := by field_simp
  ext <;> simp only [jet,Pi.div_apply,Prod.fst_sub,Prod.snd_sub]
  · rw [norm_div,log_div (by positivity) (by positivity)]
  rw [deriv_div hf.smooth.differentiableAt hg.smooth.differentiableAt k,e,Complex.sub_im]

lemma d_pair (hf : Good f x) (hg : Good g x) (e : ∀ᶠ t in 𝓝 x, 1-f t = g t) :
    HasDerivAt (fun t => D (f t)) (area (jet f x) (jet g x)) x := by
  have he : (fun t => 1-f t) =ᶠ[𝓝 x] g := e
  have h : 1-f x = g x := he.eq_of_nhds
  have hd : -deriv f x = deriv g x :=
    (hf.smooth.differentiableAt.hasDerivAt.const_sub (1:ℂ)).unique
      (hg.smooth.differentiableAt.hasDerivAt.congr_of_eventuallyEq he)
  have r := d_shape hf.smooth hf.regular (by rw [h];exact hg.regular)
  rw [rate,h,hd] at r
  exact r

end ZeroSeminorm.Vol
