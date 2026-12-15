module

public import Matrices.AdelicAdditiveCocycle
public import Matrices.AdelicAdditiveFibreMeasure

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

abbrev AdelColumnData (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  AdelicVector K (n+1) × AdelicGL K n × AdelicVector K n

def adelicColumnMap (b : Fin (n+1)) (z : AdelColumnData K n) : AdelicGL K (n+1) :=
  additiveSection 0 b z.1 * additiveStabilizer z.2.2 z.2.1

theorem adelicColumnMap_measurable (b : Fin (n+1)) :
    Measurable (adelicColumnMap (K:=K) b) :=
  ((additiveSection_measurable 0 b).comp measurable_fst).mul
    (additiveStabilizer_measurable.comp (measurable_snd.snd.prodMk measurable_snd.fst))

def adelicColumnWeight (z : AdelColumnData K n) : ℝ≥0∞ :=
  (adelicImageVolume z.2.1)⁻¹

theorem adelicColumnWeight_measurable :
    Measurable (adelicColumnWeight (K:=K) (n:=n)) :=
  (adelicImageVolume_measurable.comp measurable_snd.fst).inv

def adelicColumnMeasure (b : Fin (n+1)) (μ : Measure (AdelicGL K n)) :
    Measure (AdelicGL K (n+1)) :=
  (((adelicVectorHaar K (n+1)).prod (μ.prod (adelicVectorHaar K n))).withDensity
    adelicColumnWeight).map (adelicColumnMap b)

theorem adelicColumnMeasure_lintegral (b : Fin (n+1)) (μ : Measure (AdelicGL K n)) [SFinite μ]
    {f : AdelicGL K (n+1) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ g, f g ∂adelicColumnMeasure b μ) =
      ∫⁻ x, additiveFibre μ f (additiveSection 0 b x) ∂adelicVectorHaar K (n+1) := by
  have hmf : Measurable (fun z => f (adelicColumnMap b z)) := hf.comp (adelicColumnMap_measurable b)
  rw [adelicColumnMeasure,lintegral_map hf (adelicColumnMap_measurable _),
    lintegral_withDensity_eq_lintegral_mul _ adelicColumnWeight_measurable
      hmf,lintegral_prod]
  · unfold additiveFibre
    apply lintegral_congr
    intro x
    rw [lintegral_prod]
    · apply lintegral_congr
      intro Y
      rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (adelicImageVolume_ne_zero Y))]
      rfl
    · exact ((adelicColumnWeight_measurable.mul hmf).comp
        (measurable_prodMk_left (x := x))).aemeasurable
  · exact (adelicColumnWeight_measurable.mul hmf).aemeasurable

theorem adelicColumnMeasure_translate (b : Fin (n+1)) (hb : 0 ≠ b)
    (μ : Measure (AdelicGL K n)) [SFinite μ] [μ.IsMulLeftInvariant]
    {f : AdelicGL K (n+1) → ℝ≥0∞} (hf : Measurable f) (g : AdelicGL K (n+1)) :
    (∫⁻ h, f (g*h) ∂adelicColumnMeasure b μ) = ∫⁻ h, f h ∂adelicColumnMeasure b μ := by
  have hm : Measurable (fun h => f (g*h)) := hf.comp (measurable_const.mul measurable_id)
  have he : Measurable (fun x => additiveFibre μ f (additiveSection 0 b x)) :=
    (additiveFibre_measurable μ hf).comp (additiveSection_measurable _ _)
  rw [adelicColumnMeasure_lintegral b μ hm,adelicColumnMeasure_lintegral b μ hf,
    ← adelicVectorAction_lintegral g he]
  apply lintegral_congr_ae
  filter_upwards [adelicColumnCocycle b hb g] with x hx
  obtain ⟨v,Z,hz,hv⟩ := hx
  have hi : additiveFibre μ (fun h => f (g*h)) (additiveSection 0 b x) =
      additiveFibre μ f (g * additiveSection 0 b x) := by
    unfold additiveFibre
    simp_rw [mul_assoc]
  rw [hi,hz,additiveFibre_translate,hv]

instance adelicColumnMeasure_sFinite (b : Fin (n+1)) (μ : Measure (AdelicGL K n)) [SFinite μ] :
    SFinite (adelicColumnMeasure b μ) := by
  unfold adelicColumnMeasure
  infer_instance

theorem adelicColumnMeasure_left (b : Fin (n+1)) (hb : 0 ≠ b)
    (μ : Measure (AdelicGL K n)) [SFinite μ] [μ.IsMulLeftInvariant] :
    (adelicColumnMeasure b μ).IsMulLeftInvariant where
  map_mul_left_eq_self g := by
    apply Measure.ext_of_lintegral
    intro f hf
    have h : Measurable (fun x => g*x) := measurable_const.mul measurable_id
    rw [lintegral_map hf h]
    exact adelicColumnMeasure_translate b hb μ hf g

end
end Matrices
