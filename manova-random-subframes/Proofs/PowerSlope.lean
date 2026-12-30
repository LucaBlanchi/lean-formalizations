module

public import Proofs.NoiseShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

open MeasureTheory
open scoped NNReal
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s γ δ : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}

omit [DecidableEq ι] in
theorem Tight.aspect_real {F : Matrix κ ι ℂ} (hf : Tight γ F) :
    (Fintype.card κ:ℝ) = γ*Fintype.card ι := by
  rw [mul_comm]
  exact_mod_cast hf.aspect.symm

omit [DecidableEq ι] in
theorem Tight.cov {F : Matrix κ ι ℂ} (hf : Tight γ F) (hg : 0 < γ) :
    F*Fᴴ = ((γ⁻¹:ℝ):ℂ) • (1:Mat κ) := by
  have hn : (γ:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [←hf.1,smul_smul,Complex.ofReal_inv,inv_mul_cancel₀ hn,one_smul]

theorem power_slope [Nonempty ι] (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (F : Matrix κ ι ℂ) (hf : Tight γ F) (hs : 0 ≤ s) :
    s*(powerError μ γ F - (1-γ/(γ+b)*b)) - γ*s^2 ≤
      powerLaw μ γ b-powerCapacity μ F := by
  obtain ⟨hp,hq,_,hr⟩ := root_parameters hg hg' hb rfl
  have hi1 := (iid_log_estimate hp hq hb hr hc hi F).1
  obtain ⟨hi2,hu⟩ := iid_log_estimate hp hq hb hr hc hi (attenuate s F)
  have he := (power_trace_integrable (μ:=μ) F).const_mul s
  have hl := integral_mono ((hi1.add he).sub (integrable_const (Fintype.card κ*s^2)))
    (hi2.add (integrable_const (Fintype.card κ*Real.log (1+s)))) (attenuation_lower hs F)
  rw [integral_sub' (hi1.add he) (integrable_const _),integral_add' hi1 he,
      integral_add' hi2 (integrable_const _),integral_const_mul,integral_const,integral_const,
      probReal_univ,one_smul,one_smul] at hl
  have h := attenuation_upper hs hg F hf b
  rw [hf.aspect_real] at hl h
  have h0 : γ-γ/(γ+b)*(b:ℝ) = γ*(γ/(γ+b)) := by
    have := b.2
    field_simp;ring
  have hn : 0 < (Fintype.card ι:ℝ) := by positivity
  unfold powerLaw powerCapacity powerError
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sub,mul_left_comm _ s,mul_sub,mul_add,mul_div_cancel₀ _ hn.ne',
    mul_sub (Fintype.card ι:ℝ) (_ + _) (_ / _),mul_div_cancel₀ _ hn.ne']
  linarith only [hl,hu,h,congrArg (fun y => (Fintype.card ι:ℝ)*s*y) h0]

theorem power_squared [Nonempty ι] (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (F : Matrix κ ι ℂ) (hf : Tight γ F) :
    (powerError μ γ F - (1-γ/(γ+b)*b))^2 ≤ 4*(powerLaw μ γ b-powerCapacity μ F) := by
  have hh := iid_mmse hg hg' hb rfl hc F hf.aspect_real (hf.cov hg)
  let d := powerError μ γ F - (1-γ/(γ+b)*b)
  have hd : 0 ≤ d := sub_nonneg.mpr hh
  have hs := power_slope hg hg' hb hc hi F hf (by positivity : 0 ≤ d/2)
  change d^2 ≤ _
  change d/2*d-γ*(d/2)^2 ≤ _ at hs
  linarith only [hs,mul_le_mul_of_nonneg_right hg'.le (sq_nonneg d)]

end ManovaMoments
