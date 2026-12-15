module

public import Matrices.CoverLast
public import Matrices.FullCell
public import Matrices.ReducedExistence

@[expose] public section


namespace Matrices
open Module Submodule MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def latticeCellRadius (L : Submodule ℤ E) :=
  let d := finrank ℝ E
  d * ((d : ℝ) * (2:ℝ)^d * (2^d * successive L (d-1)))

theorem exists_cell_radius (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ S : Set E, MeasurableSet S ∧ ExactCell L.toAddSubgroup S ∧
      ∀ y ∈ S, ‖y‖ ≤ latticeCellRadius L := by
  let d := finrank ℝ E
  obtain ⟨v,w,u,h,hv,hs⟩ := exists_reduced_frame L IsZLattice.span_top (rfl : finrank ℝ E = d)
  let b := basisOfLinearIndependentOfCardEqFinrank' v hv (Fintype.card_fin d)
  have hb : ⇑b = v := by simp [b]
  obtain ⟨hm,he⟩ := basis_cell_measurable b
  rw [hb,hs] at he
  refine ⟨_,hm,he,?_⟩
  intro y hy
  have hn := h.norm_le_last hv
  rw [hs] at hn
  calc
    ‖y‖ = ‖∑ i, b.repr y i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ i, ‖b.repr y i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d, (d:ℝ) * 2^d * (2^d * successive L (d-1)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hy i).1, hb]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hy i).2.le).trans (hn i)
    _ = _ := by simp [latticeCellRadius,d]

end Matrices
