module

public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section


namespace Matrices
open MeasureTheory MeasureTheory.Measure MeasurableSpace Set
open scoped ENNReal

variable {ι : Type*} {X Z : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Z i)]

/-- Separate the continuous and discrete coordinates, allowing different
dimensions in each block. -/
def mixedUncurry (X Z : ι → Type*) [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Z i)] :
    (∀ i, X i × Z i) ≃ᵐ ((∀ i, X i) × (∀ i, Z i)) where
  toFun p := (fun i => (p i).1, fun i => (p i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply i).snd)
  measurable_invFun := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)

variable [Fintype ι] (μ : ∀ i, Measure (X i)) (ν : ∀ i, Measure (Z i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]

theorem measurePreserving_mixedUncurry :
    MeasurePreserving (mixedUncurry X Z) (Measure.pi fun i => (μ i).prod (ν i))
      ((Measure.pi μ).prod (Measure.pi ν)) := by
  refine ⟨(mixedUncurry X Z).measurable, Eq.symm ?_⟩
  refine prod_eq_generateFrom generateFrom_pi generateFrom_pi isPiSystem_pi isPiSystem_pi
    (FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn)
    (FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn) ?_
  rintro _ ⟨s, _, rfl⟩ _ ⟨t, _, rfl⟩
  have he : mixedUncurry X Z ⁻¹' (univ.pi s ×ˢ univ.pi t) = univ.pi fun i => s i ×ˢ t i := by
    ext y
    simp [mixedUncurry, Set.mem_pi, forall_and]
  rw [MeasurableEquiv.map_apply, he]
  simp only [pi_pi, prod_prod, Finset.prod_mul_distrib]

theorem lintegral_mixedUncurry (f : (∀ i, X i × Z i) → ℝ≥0∞) :
    (∫⁻ p, f p ∂Measure.pi fun i => (μ i).prod (ν i)) =
      ∫⁻ q, f (fun i => (q.1 i, q.2 i)) ∂(Measure.pi μ).prod (Measure.pi ν) :=
  (measurePreserving_mixedUncurry μ ν).symm _ |>.lintegral_map_equiv f _

theorem lintegral_mixed_iterated {f : (∀ i, X i × Z i) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂Measure.pi fun i => (μ i).prod (ν i)) =
      ∫⁻ x, ∫⁻ z, f (fun i => (x i, z i)) ∂Measure.pi ν ∂Measure.pi μ := by
  rw [lintegral_mixedUncurry μ ν]
  exact lintegral_prod _ (hf.comp (mixedUncurry X Z).symm.measurable).aemeasurable

end Matrices
