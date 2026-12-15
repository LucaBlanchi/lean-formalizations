module

public import Matrices.PrescribedRatUpper
public import Matrices.PrescribedCompactCell

@[expose] public section

namespace Matrices.Prescribed
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000

theorem measure_preserving_lower {X Y Z : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} [SFinite ν]
    {f : X × Y → Z} (hf : MeasurePreserving f (μ.prod ν) ρ)
    {s : Set Y} (hs : MeasurableSet s) (hv : ν s = 1)
    {g : Z → ℝ≥0∞} (hg : Measurable g) (h : X → ℝ≥0∞)
    (hl : ∀ x y,y ∈ s → h x ≤ g (f (x,y))) :
    (∫⁻ x,h x ∂μ) ≤ ∫⁻ z,g z ∂ρ := by
  rw [← hf.lintegral_comp hg,lintegral_prod (fun z => g (f z)) (hg.comp hf.measurable).aemeasurable]
  apply lintegral_mono
  intro x
  calc
    h x = ∫⁻ _ in s,h x ∂ν := by rw [setLIntegral_const,hv,mul_one]
    _ ≤ ∫⁻ y in s,g (f (x,y)) ∂ν := setLIntegral_mono' hs (hl x)
    _ ≤ _ := setLIntegral_le_lintegral _ _

variable {r : ℕ} (m : Fin r → ℕ)
abbrev rationalUHaar :=
  unipotentHaar m RatA (upperGrid m (additiveAdeleHaar (𝓞 ℚ) ℚ))

instance upper_sigma {R : Type} [CommRing R] [MeasurableSpace R] (μ : Measure R) [SigmaFinite μ] :
    SigmaFinite (show Measure (UnipotentCoordinates m R) from Measure.pi (upperGrid m μ)) :=
  inferInstanceAs (SigmaFinite (Measure.pi fun p : UpperPair r =>
    Measure.pi fun _ : Fin (m p.val.1) => Measure.pi fun _ : Fin (m p.val.2) => μ))

instance rationalUHaar_sfinite : SFinite (rationalUHaar m) := by
  unfold rationalUHaar unipotentHaar
  infer_instance

theorem adelic_window (γ : GL (BlockIndex m) ℝ)
    {F : Layers m → blockUnipotent m RatA → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    (hl : ∀ g d,d ∈ compactDiag m → ∀ X y,y ∈ compactUpper m →
      parJac m (diagVal m g) *
        windowTest ((∑ i,m i : ℕ)+1 : ℝ) (parPoint m (diagVal m g) X * γ.val) ≤
          F (layersJoin m (g,d)) (uJoin m (X,y))) :
    blockSphere m * windowMass (∑ i,m i) ≤
      qrSphereMass (∑ i,m i) * ∫⁻ g,∫⁻ u,F g u ∂rationalUHaar m ∂layersHaar m := by
  rw [window_parabolic]
  apply mul_le_mul_right
  refine measure_preserving_lower (layersJoin_preserving m) (compactDiag_measurable m)
    (compactDiag_mass m) (g:=fun g => ∫⁻ u,F g u ∂rationalUHaar m) hF.lintegral_prod_right' _ ?_
  intro g d hd
  rw [← lintegral_const_mul' _ _ (parJac_ne_top m _)]
  exact measure_preserving_lower (uJoin_preserving m) (compactUpper_measurable m)
    (compactUpper_mass m) (hF.comp (measurable_const.prodMk measurable_id)) _ (hl g d hd)

end
end Matrices.Prescribed
