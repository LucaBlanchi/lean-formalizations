module

public import Matrices.PrescribedHaarQR
public import Matrices.AdelicCanonicalHaar

@[expose] public section

namespace Matrices.Prescribed
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section

abbrev TrigParams (n : ℕ) := (Fin n → ℝ) × (UpperPair n → ℝ)

def toTrig (n : ℕ) (x : TrigParams n) := diagonal (exp ∘ x.1) * unitUpper x.2

def trigHaar (n : ℕ) := Measure.map (fun g => qrUpper g.val) (realGLHaar (Fin n))

def trigWeight (n : ℕ) (x : TrigParams n) := qrSphereMass n * localDensity x.1

theorem measurable_trig (n : ℕ) : Measurable (toTrig n) := by
  refine measurable_rect_mul ?_ (measurable_unitUpper.comp measurable_snd)
  apply Measurable.of_eval_matrix
  intro i j
  simp only [diagonal_apply,Function.comp_apply]
  split_ifs
  · exact Real.measurable_exp.comp ((measurable_pi_apply i).comp measurable_fst)
  exact measurable_const

theorem measurable_density (n : ℕ) : Measurable (localDensity (n:=n)) := by
  apply Measurable.ennreal_ofReal
  refine Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ => ?_
  exact (Real.measurable_exp.comp (measurable_pi_apply i)).div
    (Real.measurable_exp.comp (measurable_pi_apply j))

theorem measurable_weight (n : ℕ) : Measurable (trigWeight n) :=
  measurable_const.mul ((measurable_density n).comp measurable_fst)

theorem trig_preserving (n : ℕ) :
    MeasurePreserving (toTrig n) (volume.withDensity (trigWeight n)) (trigHaar n) := by
  refine ⟨measurable_trig n,?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  erw [trigHaar,lintegral_map hf (measurable_trig _),
    lintegral_map hf (show Measurable (fun g : GL (Fin n) ℝ => qrUpper g.val) from
      measurable_qrUpper.comp real_val_embedding.measurable),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_weight n) (hf.comp (measurable_trig n)),
    haar_qr hf,Measure.volume_eq_prod,lintegral_prod]
  · rw [← lintegral_const_mul' _ _ (qrSphereMass_ne_top n)]
    apply lintegral_congr
    intro t
    change (∫⁻ u,(qrSphereMass n * localDensity t) * f (diagonal (exp ∘ t) * unitUpper u)) = _
    rw [lintegral_const_mul' (qrSphereMass n * localDensity t) _ (ENNReal.mul_ne_top (qrSphereMass_ne_top _) ENNReal.ofReal_ne_top),
      mul_assoc]
  exact ((measurable_weight n).mul (hf.comp (measurable_trig n))).aemeasurable

instance trig_sigmaFinite (n : ℕ) : SigmaFinite (trigHaar n) := by
  have he : Function.Injective (toTrig n) := by
    intro x y h
    obtain ⟨hl,hr⟩ := logUnitUpper_injective h
    exact Prod.ext hl hr
  have hs : SigmaFinite (volume.withDensity (trigWeight n)) :=
    SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.mul_ne_top
      (qrSphereMass_ne_top _) ENNReal.ofReal_ne_top
  rw [← (trig_preserving n).map_eq]
  have : MeasurableSpace.CountablySeparated (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (MeasurableSpace.CountablySeparated (Fin n → Fin n → ℝ))
  exact ((measurable_trig n).measurableEmbedding he).sigmaFinite_map

end
end Matrices.Prescribed
