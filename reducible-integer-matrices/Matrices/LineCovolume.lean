module

public import Matrices.FrameCovolume
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

@[expose] public section


namespace Matrices
open Submodule Module MeasureTheory

/-- The covolume of a cyclic lattice in a one-dimensional Euclidean space. -/
theorem line_covolume {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : E) (hv : v ≠ 0) (hd : finrank ℝ E = 1) :
    ZLattice.covolume (span ℤ ({v} : Set E)) = ‖v‖ := by
  have h : ReducedFrame (fun _ : Fin 1 => v) (fun _ : Fin 1 => v)
      (fun (_ : Fin 1) (_ : Fin 1) => (1:ℝ)) := by
    constructor
    · exact fun _ => hv
    · intro i j hij
      exact (hij (Subsingleton.elim _ _)).elim
    · exact fun _ => rfl
    · intro i j hij
      exact ((not_lt_of_ge (le_of_eq (Subsingleton.elim _ _))) hij).elim
    · intro i j hij
      exact ((not_lt_of_ge (le_of_eq (Subsingleton.elim _ _))) hij).elim
    · intro j
      simp
    · intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      omega
  have hi : LinearIndependent ℝ (fun _ : Fin 1 => v) := linearIndependent_unique_iff.mpr hv
  have hs : Set.range (fun _ : Fin 1 => v) = {v} := Set.range_const
  have hc := h.covolume_eq hi hd (by rw [hs])
  simpa using hc

end Matrices
