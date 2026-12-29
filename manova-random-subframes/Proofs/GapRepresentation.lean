module

public import Proofs.PowerAffine
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Real MeasureTheory Finset Function
open scoped NNReal
open Matrix
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {γ p h : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}

theorem power_gap_mean (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hh : h=γ/(γ+b)) (hc : ∫ t, centred h b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (F : Matrix κ ι ℂ) [Nonempty ι] :
    Fintype.card ι * (powerLaw μ γ b-powerCapacity μ F) =
      Fintype.card ι * (γ*Real.log (1+b/γ)) -
      ∫ x, Real.log (normalDet h b F x) ∂Measure.pi (fun _ : ι => μ) := by
  obtain ⟨hp,hq,_,hr⟩ := root_parameters hg hg' hb hh
  let ν := Measure.pi (fun _ : ι => μ)
  let v (i : ι) (x : ι → ℝ≥0) := Real.log (tilt h b (x i))
  have hi' := log_tilt_integrable hp hq hr hi
  have hv (i : ι) (_ : i∈univ) : Integrable (v i) ν :=
    (measurePreserving_eval (fun _ : ι => μ) i).integrable_comp_of_integrable hi'
  have he (i : ι) : (∫ x, v i x ∂ν) = ∫ t, Real.log (tilt h b t) ∂μ :=
    integral_comp_eval (μ:=fun _ : ι => μ) (i:=i) hi'.aestronglyMeasurable
  have hd := (iid_log_estimate hp hq hb hr hc hi F).1
  have hw (x : ι → ℝ≥0) : Real.log (normalDet h b F x) =
      Real.log (powerDet F x) - ∑ i, v i x := by
    have ht (i : ι) : 0 < tilt h b (x i) := tilt_pos hp hr _
    rw [normalDet,Real.log_div (zero_lt_one.trans_le (power_ge_one _ _)).ne'
      (prod_pos fun i _ => ht i).ne',Real.log_prod (fun i _ => (ht i).ne')]
  simp_rw [hw]
  rw [integral_sub hd (integrable_finsetSum univ hv),integral_finsetSum univ hv]
  change _ = _ - (_ - ∑ i, ∫ x, v i x ∂ν)
  simp only [he,sum_const,card_univ,nsmul_eq_mul,powerCapacity,powerLaw,←hh]
  field_simp
  ring

theorem two_log_mean (F : Matrix κ ι ℂ) (hh : 0 < h) (hhb : h*b < 1)
    (p : ℝ) (a c : ℝ≥0) :
    E p (fun v => Real.log (normalDet h b F (twoPower a c v))) =
      E p (fun v => Real.log (powerDet F (twoPower a c v))) -
      Fintype.card ι * (p*Real.log (tilt h b c)+(1-p)*Real.log (tilt h b a)) := by
  let u (i : ι) (v : Bits ι) := Real.log (tilt h b (twoPower a c v i))
  have he (i) : E p (u i)=p*Real.log (tilt h b c)+(1-p)*Real.log (tilt h b a) := by
    rw [←E_smooth p i (u i)]
    simp [u,twoPower,E_const]
  have hw (v) : Real.log (normalDet h b F (twoPower a c v)) =
      Real.log (powerDet F (twoPower a c v)) - ∑ i, u i v := by
    have ht (i) : 0 < tilt h b (twoPower a c v i) := tilt_pos hh hhb _
    rw [normalDet,Real.log_div (zero_lt_one.trans_le (power_ge_one _ _)).ne'
      (prod_pos fun i _ => ht i).ne',Real.log_prod (fun i _ => (ht i).ne')]
  simp_rw [hw]
  rw [E_sub,E_sum p u]
  simp [he,mul_add]

theorem two_log_power (F : Matrix κ ι ℂ) (c : ℝ≥0) (v : Bits ι) :
    Real.log (powerDet F (twoPower 0 c v)) = logPower F v c := by
  have hd : diagonal (fun j => (twoPower 0 c v j:ℂ)) = (c:ℂ) • mask 0 v := by
    unfold mask
    rw [←diagonal_smul]
    congr 1;funext i
    cases hv : v i <;> simp [hv,twoPower,bit]
  rw [powerDet,powerMatrix,hd,Matrix.mul_smul,Matrix.smul_mul,logPower,signal,ridge_product]

end ManovaMoments
