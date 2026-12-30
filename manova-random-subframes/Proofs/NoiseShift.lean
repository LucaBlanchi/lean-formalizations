module

public import Proofs.TightLoss
public import Proofs.UniformLimit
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
variable {s γ : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}

def attenuate (s : ℝ) (F : Matrix κ ι ℂ) := (Real.sqrt (1+s)⁻¹:ℂ) • F

omit [Fintype κ] [DecidableEq κ] in
theorem attenuate_matrix (hs : 0 ≤ s) (F : Matrix κ ι ℂ) (x : ι → ℝ≥0) :
    powerMatrix (attenuate s F) x = (((1+s)⁻¹:ℝ):ℂ) • powerMatrix F x := by
  have he : (Real.sqrt (1+s)⁻¹:ℂ)*(Real.sqrt (1+s)⁻¹:ℂ) = (((1+s)⁻¹:ℝ):ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by positivity : 0 ≤ (1+s)⁻¹)
  rw [powerMatrix,powerMatrix,attenuate,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,he]

theorem log_offset {r : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Real.log (1+(1+s)⁻¹*r) + Real.log (1+s) = Real.log (1+r) + Real.log (1+s/(1+r)) := by
  rw [←Real.log_mul (by positivity) (by positivity),←Real.log_mul (by positivity) (by positivity)]
  congr 1;field_simp;ring

theorem log_offset_lower {r : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Real.log (1+r) + s*(1+r)⁻¹ - s^2 ≤ Real.log (1+(1+s)⁻¹*r) + Real.log (1+s) := by
  let t := s/(1+r)
  have ht : 0 ≤ t := by unfold t;positivity
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 1+t))
  rw [Real.log_inv] at h
  have hh : t-t^2 ≤ 1-(1+t)⁻¹ := by
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [pow_nonneg ht 3]
  have hx : t ≤ s := div_le_self hs (by linarith)
  rw [log_offset hr hs,←div_eq_mul_inv]
  change Real.log (1+r) + t - s^2 ≤ Real.log (1+r) + Real.log (1+t)
  linarith only [h,hh,pow_le_pow_left₀ ht hx 2]

theorem attenuation_lower (hs : 0 ≤ s) (F : Matrix κ ι ℂ) (x : ι → ℝ≥0) :
    Real.log (powerDet F x) + s*rt (powerW F x) - Fintype.card κ*s^2 ≤
      Real.log (powerDet (attenuate s F) x) + Fintype.card κ * Real.log (1+s) := by
  have he := spec_det _ (power_psd F x) 1
  have ht := spec_inv _ (power_psd F x) 1 zero_le_one
  simp only [Complex.ofReal_one,one_smul,one_mul] at he ht
  have h := sum_le_sum (s:=univ) (fun i _ =>
    log_offset_lower ((power_psd F x).eigenvalues_nonneg i) hs)
  rw [powerDet,he,powerW,ht,powerDet,attenuate_matrix hs,spec_det _ (power_psd F x),
    Real.log_prod (fun i _ => by have := (power_psd F x).eigenvalues_nonneg i;positivity),
    Real.log_prod (fun i _ => by have := (power_psd F x).eigenvalues_nonneg i;positivity)]
  simpa only [sum_sub_distrib,sum_add_distrib,←Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul] using h

theorem attenuation_upper (hs : 0 ≤ s) (hg : 0 < γ) (F : Matrix κ ι ℂ)
    (hf : Tight γ F) (b : ℝ≥0) :
    Real.log (powerDet (attenuate s F) (fun _ => b)) + Fintype.card κ * Real.log (1+s) ≤
    Fintype.card κ * (Real.log (1+b/γ) + s*(γ/(γ+b))) := by
  have hx (i) : lambdas F i = γ⁻¹ := by
    rw [←one_div,eq_div_iff hg.ne',mul_comm,hf.normalized]
  have hd : diagonal (fun _ : ι => (b:ℂ)) = (b:ℂ) • (1:Mat ι) := by
    classical
    ext i j;by_cases hij : i = j <;> simp [hij,one_apply]
  have hh : powerDet (attenuate s F) (fun _ => b) = (1+(1+s)⁻¹*((b:ℝ)/γ))^Fintype.card κ := by
    rw [powerDet,attenuate_matrix hs,powerMatrix,hd,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      smul_smul,←Complex.ofReal_mul,spec_det _ (posSemidef_self_mul_conjTranspose F)]
    change (∏ i, (1+(1+s)⁻¹*b*lambdas F i)) = _
    simp [hx,div_eq_mul_inv,mul_assoc]
  have hb : (0:ℝ) ≤ b := b.2
  rw [hh,Real.log_pow,←mul_add,log_offset (by positivity) hs]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add le_rfl
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  field_simp;ring

end ManovaMoments
