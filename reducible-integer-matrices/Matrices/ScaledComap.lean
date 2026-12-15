module

public import Matrices.PrescribedHaar

@[expose] public section

namespace Matrices
open Set MeasureTheory
open scoped ENNReal
noncomputable section

 theorem scaled_comap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {j : X → Y} (hj : MeasurableEmbedding j) {μ : Measure Y}
    {f : X → X} {g : Y → Y} (hg : Measurable g) (hi : Function.Injective g)
    (hfs : Function.Surjective f) (he : ∀ x, j (f x) = g (j x))
    {c : ℝ≥0∞} (hm : Measure.map g μ = c • μ) :
    Measure.map f (μ.comap j) = c • (μ.comap j) := by
  have hf : Measurable f := hj.measurable_comp_iff.mp
    (by rw [show j ∘ f = g ∘ j from funext he];exact hg.comp hj.measurable)
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hf hS,hj.comap_apply,Measure.smul_apply,smul_eq_mul,hj.comap_apply]
  have hset : j '' (f ⁻¹' S) = g ⁻¹' (j '' S) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨f x,hx,he x⟩
    · rintro ⟨x,hx,hy⟩
      obtain ⟨z,rfl⟩ := hfs x
      exact ⟨z,hx,hi ((he z).symm.trans hy)⟩
  rw [hset,←Measure.map_apply hg (hj.measurableSet_image' hS),hm,
    Measure.smul_apply,smul_eq_mul]

end
end Matrices
