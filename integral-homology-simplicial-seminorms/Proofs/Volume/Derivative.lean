module
public import Proofs.Volume.Shape

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

variable {f g : ℝ → ℂ} {x : ℝ} {a b : ℂ}

lemma d_angle (h : HasDerivAt f a x) (hi : (f x).im ≠ 0) :
    HasDerivAt (fun t => angle (f t))
      ((-log (f x).im + log ‖f x‖ - log 2)*(a/f x).im) x := by
  have hn : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr (fun e => hi (by rw [e];rfl))
  have hd : HasDerivAt (fun t => (f t).arg) (a/f x).im x := by
    have e := Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ (h.clog_real (Or.inr hi))
    simpa [Function.comp_def, Complex.log_im] using e
  have e := (lob_d (x:=(f x).arg) (by rw [Complex.sin_arg];exact div_ne_zero hi hn)).comp x hd
  rw [Complex.sin_arg,log_div hi hn,neg_sub,sub_eq_neg_add (log ‖f x‖)] at e
  exact e

def rate (z v : ℂ) := log ‖z‖ * ((-v)/(1-z)).im - log ‖1-z‖ * (v/z).im

lemma d_nonreal (h : HasDerivAt f a x) (hi : (f x).im ≠ 0) :
    HasDerivAt (fun t => D (f t)) (rate (f x) a) x := by
  have h₀ : f x ≠ 0 := fun e => hi (by rw [e];rfl)
  have hj : (1-f x).im ≠ 0 := by simpa using hi
  have h₁ : 1-f x ≠ 0 := fun e => hj (by rw [e];rfl)
  have he : ((1-f x)/f x).im = -(f x).im / ‖f x‖^2 := by
    rw [sub_div,div_self h₀,one_div,Complex.sub_im,Complex.one_im,sub_zero,Complex.inv_im,Complex.sq_norm]
  have hk : ((1-f x)/f x).im ≠ 0 := by rw [he];exact div_ne_zero (neg_ne_zero.mpr hi) (by positivity)
  have g : HasDerivAt (fun t => 1-f t) (-a) x := h.const_sub _
  have u := ((d_angle h hi).sub (d_angle g hj)).add (d_angle (g.div h h₀) hk)
  simp only [Pi.div_apply] at u
  have eq : ((-a * f x - (1 - f x) * a) / (f x)^2) / ((1-f x) / f x) =
      (-a)/(1-f x) - a/f x := by field_simp
  rw [eq,Complex.sub_im,he,log_div (neg_ne_zero.mpr hi) (by positivity),log_neg_eq_log,log_pow,
    norm_div,log_div (norm_ne_zero_iff.mpr h₁) (norm_ne_zero_iff.mpr h₀),
    Complex.sub_im,Complex.one_im,zero_sub,log_neg_eq_log] at u
  convert u using 1
  · rfl
  unfold rate
  push_cast
  ring

end ZeroSeminorm.Vol
