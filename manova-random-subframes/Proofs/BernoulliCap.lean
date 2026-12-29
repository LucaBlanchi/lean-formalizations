module

public import Proofs.GapRepresentation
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

theorem power_to_bernoulli (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hh : h=γ/(γ+b)) {R : ℝ≥0} (hR : b < R)
    {e : ℝ} (hp : p=b*tilt h b R/R) (he : e=h*R/tilt h b R) :
    0 < p ∧ p < 1 ∧ Benchmark γ p R e ∧
    γ*Real.log (1+b/γ) + (p*Real.log (tilt h b R)+(1-p)*Real.log (tilt h b 0)) =
      p*logLaw γ p e := by
  obtain ⟨hl,_,hq,hr⟩ := root_parameters hg hg' hb hh
  have hb' : (0:ℝ) < b := hb
  have hR' : (b:ℝ) < R := hR
  have hR0 := hb'.trans hR'
  have ht := tilt_pos hl hr R
  have hp0 : 0 < p := by rw [hp];positivity
  have hp1 : p < 1 := by
    rw [hp,div_lt_one hR0,tilt]
    linarith only [mul_pos (sub_pos.mpr hR') (sub_pos.mpr hr)]
  have he0 : 0 < e := by rw [he];positivity
  have he1 : e < 1 := by rw [he,div_lt_one ht,tilt];linarith
  have hy : p*e = h*b := by rw [hp,he];field_simp
  have ha : 1-p*e/γ=h := by rw [hy,hh];field_simp;ring
  have ha' : 1+b/γ = h⁻¹ := by rw [hh];field_simp
  have hz : tilt h b 0=1-h*b := by simp [tilt,sub_eq_add_neg]
  have hw : 1-e = (1-h*b)/tilt h b R := by rw [he];field_simp;unfold tilt;ring
  refine ⟨hp0,hp1,⟨he0.le,he1,hy.trans_lt hq,?_⟩,?_⟩
  · rw [ha,hw,hy,he];ring
  rw [logLaw,ha,ha',hz,hy,hw,Real.log_div (sub_pos.mpr hr).ne' ht.ne',Real.log_inv]
  field_simp
  ring

theorem bernoulli_representation [Nonempty ι] (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hh : h=γ/(γ+b)) {R : ℝ≥0} (hR : b < R)
    {e : ℝ} (hp : p=b*tilt h b R/R) (he : e=h*R/tilt h b R)
    (F : Matrix κ ι ℂ) :
    Fintype.card ι * (p*(logLaw γ p e - capacity p F R)) =
      Fintype.card ι * (γ*Real.log (1+b/γ)) -
        E p (fun v => Real.log (normalDet h b F (twoPower 0 R v))) := by
  obtain ⟨hl,_,_,hr⟩ := root_parameters hg hg' hb hh
  obtain ⟨hp0,_,_,heq⟩ := power_to_bernoulli hg hg' hb hh hR hp he
  rw [two_log_mean F hl hr,mul_sub p,←heq,capacity]
  simp_rw [two_log_power]
  field_simp
  ring

theorem bounded_power_gap [Nonempty ι] (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hh : h=γ/(γ+b)) (hc : ∫ t, centred h b t ∂μ = 0)
    {R : ℝ≥0} (hR : b < R) (hm : ∀ᵐ x ∂μ, x ≤ R)
    {e : ℝ} (hp : p=b*tilt h b R/R) (he : e=h*R/tilt h b R)
    (F : Matrix κ ι ℂ) :
    powerLaw μ γ b-powerCapacity μ F ≤ p*(logLaw γ p e - capacity p F R) := by
  obtain ⟨hl,_,_,hr⟩ := root_parameters hg hg' hb hh
  obtain ⟨hp0,hp1,_,_⟩ := power_to_bernoulli hg hg' hb hh hR hp he
  have hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ :=
    upper_nn_integrable hm (Continuous.log (by fun_prop) (fun x => by positivity))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card ι by positivity)
  rw [power_gap_mean hg hg' hb hh hc hi,bernoulli_representation hg hg' hb hh hR hp he]
  apply sub_le_sub_left
  apply tensor_bound hm ⟨hp0.le,hp1.le⟩ (normal_log_cont hl hr _)
  intro i w
  obtain ⟨c,heq⟩ := normal_affine hl hb hr F i w
  exact upper_chord hl hb hr hc hR hm hp _ (fun x => normal_positive hl hr F (update w i x)) heq

end ManovaMoments
