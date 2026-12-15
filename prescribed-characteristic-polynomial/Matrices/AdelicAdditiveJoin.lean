module

public import Matrices.AdelicAdditiveTranspose

@[expose] public section

namespace Matrices
open MeasureTheory
open scoped ENNReal Classical
noncomputable section

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  (I J : Type*) [Fintype I] [Fintype J] (μ : Measure A) (ν : Measure B)
  [SigmaFinite μ] [SigmaFinite ν]

abbrev additiveGrid (I J : Type*) [Fintype I] [Fintype J] (μ : Measure A) :=
  Measure.pi (fun _ : I => Measure.pi (fun _ : J => μ))

theorem additive_join {f : A × B → C} {ρ : Measure C} [SigmaFinite ρ]
    (h : MeasurePreserving f (μ.prod ν) ρ) :
    MeasurePreserving (fun x : (I → J → A) × (I → J → B) => fun i j => f (x.1 i j,x.2 i j))
      ((additiveGrid I J μ).prod (additiveGrid I J ν)) (additiveGrid I J ρ) := by
  have hp := (measurePreserving_arrowProdEquivProdArrow A B J (fun _ => μ) (fun _ => ν)).symm
  have ht := (measurePreserving_pi _ _ (fun _ : J => h)).comp hp
  exact (measurePreserving_pi _ _ (fun _ : I => ht)).comp
    (measurePreserving_arrowProdEquivProdArrow _ _ I
      (fun _ => Measure.pi (fun _ : J => μ)) (fun _ => Measure.pi (fun _ : J => ν))).symm

theorem additive_scaled_sigmaFinite (c : ℝ≥0∞) (hc : c ≠ ∞) : SigmaFinite (c • μ) := by
  refine ⟨⟨⟨spanningSets μ,fun _ => Set.mem_univ _,?_,iUnion_spanningSets _⟩⟩⟩
  intro i
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top hc.lt_top (measure_spanningSets_lt_top _ _)

theorem additive_grid_scale (c : ℝ≥0∞) (hc : c ≠ ∞) :
    additiveGrid I J (c • μ) = c ^ (Fintype.card J * Fintype.card I) • additiveGrid I J μ := by
  have := additive_scaled_sigmaFinite μ c hc
  have := additive_scaled_sigmaFinite (Measure.pi (fun _ : J => μ)) (c ^ Fintype.card J)
    (ENNReal.pow_ne_top hc)
  unfold additiveGrid
  simp_rw [additive_pi_scale J μ c]
  rw [additive_pi_scale,pow_mul]

end
end Matrices
