module

public import Proofs.PowerTrace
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

theorem power_rescale {t : ℝ} (ht : 0 ≤ t) (x : ℝ≥0) :
    (x:ℝ)*(t*response t x) = 1-response t x := by
  have hx : 0 ≤ (x:ℝ) := x.2
  rw [response];field_simp;ring

theorem iid_mmse [Nonempty ι] (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hh : h=γ/(γ+b)) (hc : ∫ t, centred h b t ∂μ = 0)
    (F : Matrix κ ι ℂ) (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (hf : F*Fᴴ = ((γ⁻¹:ℝ):ℂ) • (1:Mat κ)) :
    1-h*b ≤ powerError μ γ F := by
  obtain ⟨r,hr,hr',he⟩ := response_root hg hg' hb hh hc
  obtain ⟨B,C,hB,hC,hs⟩ := response_support hr he
  let G (i : ι) (x : ι → ℝ≥0) :=
    B*(powerDiag F i x-h)-C*((x i:ℝ)*powerDiag F i x-h*b)
  let ν := Measure.pi (fun _ : ι => μ)
  have hc' (i : ι) : Continuous (G i) := by
    have hu := powerDiag_cont F i
    exact (continuous_const.mul (hu.sub continuous_const)).sub
      (continuous_const.mul (((NNReal.continuous_coe.comp (continuous_apply i)).mul hu).sub
        continuous_const))
  have hi (i : ι) : Integrable (G i) ν := by
    obtain ⟨h1,h2⟩ := power_entry_integrable (μ:=μ) F i hg hf
    exact ((h1.sub (integrable_const _)).const_mul B).sub ((h2.sub (integrable_const _)).const_mul C)
  have hp (i : ι) : 0 ≤ ∫ x, G i x ∂ν := by
    apply integral_update_pos i _ (hc' i) (hi i)
    intro w
    have ht : 0 ≤ powerDiag F i (update w i 0) := val_pos (powerW_psd _ _) _ _
    let t := powerDiag F i (update w i 0)
    have hrew : (fun x => G i (update w i x)) =
        fun x => B*(t*response t x-h)-C*((1-response t x)-h*b) := by
      funext x
      unfold G;rw [power_jump,update_self,power_rescale ht]
    rw [hrew]
    simpa only [hr'] using hs _ ht
  have hsum : 0 ≤ ∫ x, ∑ i, G i x ∂ν := by
    rw [integral_finsetSum univ (fun i _ => hi i)]
    exact sum_nonneg fun i _ => hp i
  have hk : 0 < B*γ⁻¹+C := by positivity
  have hu : γ-h*b = γ*h := by
    have hb' : (0:ℝ) < b := hb
    rw [hh];field_simp;ring
  have hpoint (x) : ∑ i, G i x =
      (B*γ⁻¹+C)*(rt (powerW F x) - (γ-h*b)*Fintype.card ι) := by
    simp only [G,sum_sub_distrib,←Finset.mul_sum,power_output_sum F x hf,power_input_sum,
      sum_const,card_univ,nsmul_eq_mul,hγ]
    field_simp
    linear_combination (B*Fintype.card ι) * hu
  simp_rw [hpoint] at hsum
  rw [integral_const_mul,integral_sub (power_trace_integrable F) (integrable_const _),
    integral_const] at hsum
  have hres := nonneg_of_mul_nonneg_right hsum hk
  simp only [probReal_univ,one_smul] at hres
  rw [powerError,←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [hres]

end ManovaMoments
