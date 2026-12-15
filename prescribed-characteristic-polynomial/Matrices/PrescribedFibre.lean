module

public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section


namespace Matrices.Prescribed
open MeasureTheory
open scoped ENNReal
noncomputable section

variable {X Y H K U : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace H] [MeasurableSpace K] [MeasurableSpace U]

def Dominates (μ : Measure X) (ν : Measure H) (act : X → H → X)
    (regular support : X → Prop) (A : ℝ≥0∞) : Prop :=
  ∀ (f : X → ℝ≥0∞), Measurable f → (∀ x, f x ≠ 0 → support x) →
    ∀ C, (∀ x, regular x → (∫⁻ h,f (act x h) ∂ν) ≤ C) → (∫⁻ x,f x ∂μ) ≤ A * C

theorem fibre_product {μ : Measure X} {ν : Measure H} {σ : Measure Y} {τ : Measure K}
    {ρ : Measure U} [SFinite ν] [SFinite σ] [SFinite τ] [SFinite ρ]
    {l : X → H → X} {r : Y → K → Y} {a s : X → Prop} {b t : Y → Prop}
    {A B C D : ℝ≥0∞} (hl : Dominates μ ν l a s A) (hr : Dominates σ τ r b t B)
    (ml : ∀ x, Measurable (l x)) (mr : ∀ y, Measurable (r y))
    {F : X → Y → U → ℝ≥0∞}
    (hf : Measurable (fun z : (X × Y) × U => F z.1.1 z.1.2 z.2))
    (hs : ∀ x y u,F x y u ≠ 0 → s x ∧ t y)
    (hd : ∀ x y,a x → b y → ∃ V : Set U, MeasurableSet V ∧ ρ V ≤ D ∧
      ∀ h k u,F (l x h) (r y k) u ≠ 0 → u ∈ V)
    (hc : ∀ x y u,a x → b y →
      (∫⁻ h,∫⁻ k,F (l x h) (r y k) u ∂τ ∂ν) ≤ C) :
    (∫⁻ x,∫⁻ y,∫⁻ u,F x y u ∂ρ ∂σ ∂μ) ≤ A * (B * (C * D)) := by
  apply hl
  · exact (hf.lintegral_prod_right' (ν := ρ)).lintegral_prod_right'
  · intro x hn
    by_contra he
    have hh (y u) : F x y u = 0 := by
      by_contra h
      exact he (hs x y u h).1
    simp [hh] at hn
  intro x hx
  rw [lintegral_lintegral_swap (f := fun h y => ∫⁻ u,F (l x h) y u ∂ρ) (by
    apply Measurable.aemeasurable
    apply Measurable.lintegral_prod_right
    exact hf.comp (((ml x |>.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd))]
  apply hr
  · apply Measurable.lintegral_prod_right
    apply Measurable.lintegral_prod_right
    exact hf.comp ((((ml x).comp measurable_fst.snd).prodMk measurable_fst.fst).prodMk measurable_snd)
  · intro y hn
    by_contra he
    have hh (h u) : F (l x h) y u = 0 := by
      by_contra h'
      exact he (hs _ y u h').2
    simp [hh] at hn
  intro y hy
  obtain ⟨V,hV,hD,hv⟩ := hd x y hx hy
  rw [lintegral_lintegral_swap (f := fun k h => ∫⁻ u,F (l x h) (r y k) u ∂ρ) (by
    apply Measurable.aemeasurable
    apply Measurable.lintegral_prod_right
    exact hf.comp ((((ml x).comp measurable_fst.snd).prodMk
      ((mr y).comp measurable_fst.fst)).prodMk measurable_snd))]
  have he (h) : (∫⁻ k,∫⁻ u,F (l x h) (r y k) u ∂ρ ∂τ) =
      ∫⁻ u,∫⁻ k,F (l x h) (r y k) u ∂τ ∂ρ := by
    apply lintegral_lintegral_swap
    exact (hf.comp ((measurable_const.prodMk ((mr y).comp measurable_fst)).prodMk
      measurable_snd)).aemeasurable
  simp_rw [he]
  rw [lintegral_lintegral_swap (f := fun h u => ∫⁻ k,F (l x h) (r y k) u ∂τ) (by
    apply Measurable.aemeasurable
    apply Measurable.lintegral_prod_right
    exact hf.comp ((((ml x).comp measurable_fst.fst).prodMk
      ((mr y).comp measurable_snd)).prodMk measurable_fst.snd))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD zero_le)
  rw [← lintegral_indicator_const hV]
  apply lintegral_mono
  intro u
  by_cases hu : u ∈ V
  · rw [Set.indicator_of_mem hu]
    exact hc x y u hx hy
  have hh (h k) : F (l x h) (r y k) u = 0 := by
    by_contra h'
    exact hu (hv h k u h')
  simp [hh]

end
end Matrices.Prescribed
