module

public import Matrices.PrescribedGLHaar

@[expose] public section

namespace Matrices
open Matrix MeasureTheory
open scoped Matrix.Norms.Operator
noncomputable section

 theorem units_borel_of_inducing (R : Type*) [Monoid R] [TopologicalSpace R]
    [MeasurableSpace R] [BorelSpace R]
    (h : Topology.IsInducing (Units.val : Rˣ → R)) : BorelSpace Rˣ := by
  constructor
  change MeasurableSpace.comap Units.val ‹MeasurableSpace R› = borel Rˣ
  rw [h.eq_induced,borel_comap]
  exact congrArg (MeasurableSpace.comap (Units.val : Rˣ → R))
    (show ‹MeasurableSpace R› = borel R from BorelSpace.measurable_eq)

instance realGL_borel (n : ℕ) : BorelSpace (GL (Fin n) ℝ) := by
  have hm : BorelSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (BorelSpace (Fin n → Fin n → ℝ))
  exact units_borel_of_inducing _ Units.isOpenEmbedding_val.isEmbedding.isInducing

instance complexGL_borel (n : ℕ) : BorelSpace (GL (Fin n) ℂ) := by
  have hm : BorelSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (BorelSpace (Fin n → Fin n → ℂ))
  exact units_borel_of_inducing _ Units.isOpenEmbedding_val.isEmbedding.isInducing

end
end Matrices
