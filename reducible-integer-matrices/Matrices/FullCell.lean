module

public import Matrices.BasisCell

@[expose] public section


open MeasureTheory
namespace Matrices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every discrete full-rank subgroup admits a bounded exact cell. -/
theorem full_bounded_cell (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    (hs : Submodule.span ℝ (Γ : Set E) = ⊤) :
    ∃ s : Set E, MeasurableSet s ∧ ExactCell Γ.toAddSubgroup s ∧ Bornology.IsBounded s := by
  have : IsZLattice ℝ Γ := ⟨hs⟩
  let b := Module.Free.chooseBasis ℤ Γ
  obtain ⟨hm, he⟩ := basis_cell_measurable (b.ofZLatticeBasis ℝ)
  rw [b.ofZLatticeBasis_span ℝ] at he
  exact ⟨_, hm, he, ZSpan.fundamentalDomain_isBounded _⟩

theorem full_cell (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    (hs : Submodule.span ℝ (Γ : Set E) = ⊤) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ s : Set E, MeasurableSet s ∧ ExactCell Γ.toAddSubgroup s ∧ μ s ≠ ⊤ := by
  have := FiniteDimensional.proper ℝ E
  obtain ⟨s, hm, he, hb⟩ := full_bounded_cell Γ hs
  exact ⟨s, hm, he, hb.measure_lt_top.ne⟩

end Matrices
