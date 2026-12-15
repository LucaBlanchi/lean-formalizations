module

public import Matrices.AdelicAdditiveArchDet
public import Matrices.AdelicAdditiveWeighted
public import Matrices.AdelicAdditiveProductWeighted

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix Prescribed
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

abbrev ArchEntryData (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  (RealPlaces K → Matrix (Fin n) (Fin n) ℝ) × (ComplexPlaces K → Csq n)

def archEntryVolume (K : Type*) [Field K] [NumberField K] (n : ℕ) : Measure (ArchEntryData K n) :=
  (Measure.pi (fun _ : RealPlaces K => matrixVolume (Fin n) (Fin n))).prod
    (Measure.pi (fun _ : ComplexPlaces K => (2:ℝ≥0∞)^(n*n) • complexVol n))

def archEntryMap (g : ArchPlacesGL K n) : ArchEntryData K n :=
  (fun i => (g.1 i).val,fun j => (g.2 j).val)

def archPlaceWeight (g : ArchPlacesGL K n) : ℝ≥0∞ :=
  ((∏ i, ENNReal.ofReal ‖(g.1 i).val.det‖) * ∏ j, (ENNReal.ofReal ‖(g.2 j).val.det‖)^2)^n

theorem archEntry_preserving (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    MeasurePreserving archEntryMap ((archPlacesHaar K n).withDensity archPlaceWeight)
      (archEntryVolume K n) := by
  let r (g : GL (Fin n) ℝ) := ENNReal.ofReal ‖g.val.det‖ ^ n
  let c (g : GL (Fin n) ℂ) := (ENNReal.ofReal ‖g.val.det‖ ^ 2)^n
  have hr : Measurable r := (Units.continuous_val.matrix_det.norm.measurable.ennreal_ofReal).pow_const _
  have hc : Measurable c := ((Units.continuous_val.matrix_det.norm.measurable.ennreal_ofReal).pow_const _).pow_const _
  have hσ : SigmaFinite (matrixVolume (Fin n) (Fin n)) :=
    inferInstanceAs (SigmaFinite (volume : Measure (Fin n → Fin n → ℝ)))
  have hτ : SigmaFinite (complexVol n) :=
    inferInstanceAs (SigmaFinite (volume : Measure (Fin n → Fin n → ℂ)))
  have hτ' : SigmaFinite ((2:ℝ≥0∞)^(n*n) • complexVol n) := by
    refine ⟨⟨⟨spanningSets (complexVol n),fun _ => Set.mem_univ _,?_,iUnion_spanningSets _⟩⟩⟩
    intro i
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (by finiteness) (measure_spanningSets_lt_top _ _)
  have he := additive_weighted_pi (ι:=RealPlaces K) (μ:=realGLHaar (Fin n))
    (ν:=matrixVolume (Fin n) (Fin n)) real_val_embedding.measurable hr (fun _ => additiveReal_weighted)
  have hf := additive_weighted_pi (ι:=ComplexPlaces K) (μ:=complexGLHaar n)
    (ν:=(2:ℝ≥0∞)^(n*n) • complexVol n) complex_val_embedding.measurable hc
    (fun f hm => (additiveComplex_weighted hm).trans (by rw [lintegral_smul_measure,smul_eq_mul]))
  have h := he.prod hf
  have hmr : Measurable (fun x : RealPlaces K → GL (Fin n) ℝ => ∏ i, r (x i)) :=
    Finset.measurable_prod _ fun i _ => hr.comp (measurable_pi_apply i)
  have hmc : Measurable (fun x : ComplexPlaces K → GL (Fin n) ℂ => ∏ i, c (x i)) :=
    Finset.measurable_prod _ fun i _ => hc.comp (measurable_pi_apply i)
  rw [prod_withDensity hmr hmc] at h
  have hw : archPlaceWeight (K:=K) (n:=n) =
      fun z => (∏ i, r (z.1 i)) * ∏ j, c (z.2 j) := by
    funext g
    simp [archPlaceWeight,r,c,mul_pow,Finset.prod_pow]
  rw [hw]
  exact h

end
end Matrices
