module

public import Matrices.PrescribedFibre
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section

/-! Compact translates of normalized lattices as a majorant for the finite integral. -/
namespace Matrices.Prescribed
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
noncomputable section

variable {G H : Type} [Group G] [Group H] [MeasurableSpace G] [MeasurableSpace H]
  [MeasurableMul₂ G] [MeasurableMul₂ H] [MeasurableInv H]
  (μ : Measure G) (ν : Measure H) [SFinite μ] [SFinite ν]
  [IsMulRightInvariant μ] [IsMulRightInvariant ν]
  {ρ : H →* G} (hρ : Measurable ρ)

/- The regular region need only capture one compact fibre of unit mass
over every orbit meeting the support. No assumption on orbit stabilizers. -/
include hρ in
theorem finite_fibre {D : Set G} (hD : MeasurableSet D) {U : Set H} (hU : MeasurableSet U)
    (hu : ν U = 1) {s : G → Prop}
    (hc : ∀ x,s x → ∃ t : H,∀ u ∈ U,x * ρ (t * u⁻¹) ∈ D) :
    Dominates μ ν (fun x h => x * ρ h) (· ∈ D) s (μ D) := by
  intro f hf hs C hb
  let g := D.indicator (fun _ => (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hD
  let J (x : G) (h : H) := g (x * ρ h⁻¹) * f x
  have hj : Measurable (Function.uncurry J) :=
    (hg.comp (measurable_fst.mul (hρ.comp measurable_snd.inv))).mul (hf.comp measurable_fst)
  have hl (x : G) : f x ≤ ∫⁻ h,J x h ∂ν := by
    by_cases hz : f x = 0
    · rw [hz];exact zero_le
    obtain ⟨t,ht⟩ := hc x (hs x hz)
    rw [← lintegral_mul_right_eq_self (μ:=ν) (J x) t⁻¹]
    calc
      f x = ∫⁻ _ in U, f x ∂ν := by rw [setLIntegral_const,hu,mul_one]
      _ ≤ ∫⁻ h,J x (h*t⁻¹) ∂ν := by
        rw [← lintegral_indicator hU]
        apply lintegral_mono
        intro h
        by_cases hh : h ∈ U
        · rw [indicator_of_mem hh]
          dsimp only [J,g]
          rw [mul_inv_rev,inv_inv]
          rw [indicator_of_mem (ht h hh),one_mul]
        rw [indicator_of_notMem hh]
        exact zero_le
  have hr (h : H) : (∫⁻ x,J x h ∂μ) = ∫⁻ y,g y * f (y * ρ h) ∂μ := by
    rw [← lintegral_mul_right_eq_self (μ:=μ) (fun x => J x h) (ρ h)]
    simp only [J,map_inv,mul_inv_cancel_right]
  refine (lintegral_mono hl).trans ?_
  rw [lintegral_lintegral_swap hj.aemeasurable]
  simp_rw [hr]
  rw [lintegral_lintegral_swap (by
    exact ((hg.comp measurable_snd).mul
      (hf.comp (measurable_snd.mul (hρ.comp measurable_fst)))).aemeasurable)]
  rw [mul_comm (μ D),← lintegral_indicator_const hD]
  apply lintegral_mono
  intro y
  change (∫⁻ h,g y * f (y * ρ h) ∂ν) ≤ _
  rw [lintegral_const_mul _ (show Measurable (fun h => f (y * ρ h)) from hf.comp (measurable_const.mul hρ))]
  by_cases hy : y ∈ D
  · simp only [g,indicator_of_mem hy,one_mul]
    exact hb y hy
  simp [g,hy]

end
end Matrices.Prescribed
