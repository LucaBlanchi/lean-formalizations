module

public import Matrices.RealIntegralSection
public import Matrices.ReducedExistence
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section


namespace Matrices
open Submodule Module

noncomputable def euclideanCoordinates (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)

noncomputable def euclideanIntegerLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  ZLattice.comap ℝ (realIntegerLattice n) (euclideanCoordinates n).toLinearMap

instance euclideanIntegerLattice_discrete (n : ℕ) : DiscreteTopology (euclideanIntegerLattice n) := by
  unfold euclideanIntegerLattice
  infer_instance

instance euclideanIntegerLattice_isZLattice (n : ℕ) : IsZLattice ℝ (euclideanIntegerLattice n) := by
  unfold euclideanIntegerLattice realIntegerLattice
  infer_instance

variable {n : ℕ} (P : Submodule ℚ (Fin n → ℚ))

noncomputable def euclideanSpan : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (realSpan P).comap (euclideanCoordinates n).toLinearMap

noncomputable def euclideanSpanEquiv : euclideanSpan P ≃L[ℝ] realSpan P :=
  (euclideanCoordinates n).ofSubmodule' (realSpan P)

theorem euclideanSpan_finrank : finrank ℝ (euclideanSpan P) = finrank ℚ P :=
  (euclideanSpanEquiv P).toLinearEquiv.finrank_eq.trans (realSpan_finrank P)

noncomputable def euclideanSection : Submodule ℤ (euclideanSpan P) :=
  ZLattice.comap ℝ (realIntegralSection P) (euclideanSpanEquiv P).toLinearMap

theorem euclideanSection_eq :
    euclideanSection P =
      (euclideanIntegerLattice n).comap ((euclideanSpan P).subtype.restrictScalars ℤ) := rfl

instance euclideanSection_discrete : DiscreteTopology (euclideanSection P) := by
  unfold euclideanSection
  infer_instance

instance euclideanSection_isZLattice : IsZLattice ℝ (euclideanSection P) := by
  unfold euclideanSection
  infer_instance

theorem euclideanSection_span : span ℝ (euclideanSection P : Set (euclideanSpan P)) = ⊤ :=
  IsZLattice.span_top

/-- A reduced integral frame of the Euclidean realization of a rational subspace. -/
theorem euclideanSection_reduced :
    ∃ (v w : Fin (finrank ℚ P) → euclideanSpan P)
      (u : Fin (finrank ℚ P) → Fin (finrank ℚ P) → ℝ),
      ReducedFrame v w u ∧ LinearIndependent ℝ v ∧ span ℤ (Set.range v) = euclideanSection P :=
  exists_reduced_frame (euclideanSection P) (euclideanSection_span P) (euclideanSpan_finrank P)

end Matrices
