module

public import Matrices.TriangularAverage
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

@[expose] public section

namespace Matrices
open MeasureTheory Function Set
open scoped Classical ENNReal
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, AddCommGroup (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableAdd₂ (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] [∀ i, (μ i).IsAddLeftInvariant]
    (level : ι → ℕ) (T : (∀ i, X i) → ∀ i, X i)

 theorem triangular_translation_preserving (hT : Measurable T)
    (ht : ∀ i j, j ≠ i → level j ≤ level i → ∀ x y, T (update x i y) j = T x j)
    (hs : ∀ i x, ∃ c : X i, ∀ y, T (update x i y) i = c+y) :
    MeasurePreserving T (Measure.pi μ) (Measure.pi μ) := by
  refine ⟨hT,?_⟩
  symm
  apply Measure.pi_eq
  intro s hsm
  let g (i : ι) (x : ∀ i, X i) : ℝ≥0∞ := (s i).indicator (fun _ => 1) (T x i)
  have hg (i : ι) : Measurable (g i) :=
    (measurable_const.indicator (hsm i)).comp ((measurable_pi_apply i).comp hT)
  have hgt : ∀ i j, j ≠ i → level j ≤ level i → ∀ x y, g j (update x i y) = g j x := by
    intro i j hji hij x y
    unfold g
    rw [ht i j hji hij x y]
  have hC (i : ι) (x : ∀ i, X i) : ∫⁻ y, g i (update x i y) ∂μ i = μ i (s i) := by
    obtain ⟨c,hc⟩ := hs i x
    simp only [g,hc]
    rw [lintegral_add_left_eq_self,lintegral_indicator (hsm i),lintegral_one,Measure.restrict_apply_univ]
  rw [Measure.map_apply hT (MeasurableSet.univ_pi hsm)]
  calc
    _ = ∫⁻ x, ∏ i, g i x ∂Measure.pi μ := by
      rw [←lintegral_indicator_one ((MeasurableSet.univ_pi hsm).preimage hT)]
      apply lintegral_congr
      intro x
      change ((T ⁻¹' pi univ s).indicator (fun _ => (1:ℝ≥0∞))) x = _
      simpa [g,Set.indicator,Finset.coe_univ] using
        (Set.indicator_pi_one_apply (M₀:=ℝ≥0∞) Finset.univ s (T x))
    _ = _ := triangular_average μ level hg hgt hC

end
end Matrices
