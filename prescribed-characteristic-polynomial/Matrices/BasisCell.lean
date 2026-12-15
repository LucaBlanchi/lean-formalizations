module

public import Matrices.ExactCell
public import Mathlib.Algebra.Module.ZLattice.Basic

@[expose] public section


namespace Matrices

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]

theorem basis_exactCell (b : Module.Basis ι ℝ E) :
    ExactCell (Submodule.span ℤ (Set.range b)).toAddSubgroup (ZSpan.fundamentalDomain b) :=
  fun x => ZSpan.exist_unique_vadd_mem_fundamentalDomain b x

theorem basis_cell_measurable [MeasurableSpace E] [OpensMeasurableSpace E]
    (b : Module.Basis ι ℝ E) :
    MeasurableSet (ZSpan.fundamentalDomain b) ∧
    ExactCell (Submodule.span ℤ (Set.range b)).toAddSubgroup (ZSpan.fundamentalDomain b) :=
  ⟨ZSpan.fundamentalDomain_measurableSet b, basis_exactCell b⟩

end Matrices
