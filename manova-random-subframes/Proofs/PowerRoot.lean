module

public import Proofs.CrossPower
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

theorem root_parameters (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hh : h=γ/(γ+b)) :
    0 < h ∧ h ≤ 1 ∧ h*b < γ ∧ h*b < 1 := by
  have hb' : (0:ℝ) < b := hb
  have hr : 0 < γ+(b:ℝ) := by positivity
  have hbg : h*b < γ := by
    rw [hh,div_mul_eq_mul_div,div_lt_iff₀ hr]
    nlinarith
  exact ⟨hh.symm ▸ div_pos hg hr,hh.symm ▸ (div_le_one hr).mpr (by linarith),hbg,hbg.trans hg'⟩

theorem proxy_centred (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hh : h=γ/(γ+b)) :
    (∫ x, proxy γ (h*b) x ∂μ) = h*b ↔ (∫ x, centred h b x ∂μ) = 0 := by
  obtain ⟨hp,_,hq,hr⟩ := root_parameters hg hg' hb hh
  have he (x : ℝ≥0) : proxy γ (h*b) x =
      h*b + ((1-h*b)*h) * centred h b x := by
    have hu := proxy_den hg hg' hq.le x
    have hv := tilt_pos hp hr x
    have hb' : (0:ℝ) < b := hb
    have hq' : γ-h*b = γ*h := by rw [hh];field_simp;ring
    have hv' : γ*(1-h*b)+(γ-h*b)*x = γ*tilt h b x := by rw [hq',tilt];ring
    rw [proxy,hv',hq',centred]
    field_simp
    unfold tilt
    ring
  have hn := mul_pos (sub_pos.mpr hr) hp
  simp_rw [he]
  rw [integral_add (integrable_const _) ((centred_integrable (μ:=μ) hp hr).const_mul _),
    integral_const,integral_const_mul]
  simp [hn.ne']

theorem power_root (hg : 0 < γ) (hg' : γ < 1) (hm : 0 < μ {x | 0 < x}) :
    ∃! b : ℝ≥0, 0 < b ∧ (∫ x, centred (γ/(γ+b)) b x ∂μ) = 0 := by
  obtain ⟨y,⟨hy,hy',he⟩,hu⟩ := proxy_unique hg hg' hm
  have ht := sub_pos.mpr hy'
  let b : ℝ≥0 := ⟨γ*y/(γ-y),by positivity⟩
  have hb : 0 < b := show (0:ℝ) < γ*y/(γ-y) by positivity
  have hsol : γ/(γ+b)*b=y := by
    change γ/(γ+γ*y/(γ-y))*(γ*y/(γ-y))=y
    field_simp;ring
  refine ⟨b,⟨hb,(proxy_centred hg hg' hb rfl).mp (by rwa [hsol])⟩,?_⟩
  rintro c ⟨hc,hec⟩
  obtain ⟨hp,_,hq,_⟩ := root_parameters hg hg' hc rfl
  have hsol' : γ/(γ+(c:ℝ))*(c:ℝ) = y := hu _ ⟨mul_pos hp hc,hq,(proxy_centred hg hg' hc rfl).mpr hec⟩
  have hb' : (0:ℝ) < c := hc
  apply NNReal.eq
  change (c:ℝ)=γ*y/(γ-y)
  field_simp at hsol' ⊢
  linear_combination hsol'

theorem iid_capacity [Nonempty ι] (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ) (F : Matrix κ ι ℂ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι) :
    Integrable (fun x => Real.log (powerDet F x)) (Measure.pi (fun _ : ι => μ)) ∧
    powerCapacity μ F + ((b:ℝ)/(γ+b))^2/4 * deviation γ F / Fintype.card ι ≤ powerLaw μ γ b := by
  obtain ⟨hp,hq,_,hr⟩ := root_parameters hg hg' hb rfl
  have hh := iid_log_estimate hp hq hb hr hc hi F
  refine ⟨hh.1,?_⟩
  rw [powerCapacity,powerLaw,←add_div,div_le_iff₀ (by positivity)]
  linarith only [hh.2,power_deterministic F hg hb hγ he]

end ManovaMoments
