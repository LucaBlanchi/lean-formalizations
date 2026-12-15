module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section


namespace Matrices
open Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- Orthogonal columns w give the lengths before normalization.
u is the upper unitriangular matrix of reduced coordinates. -/
structure ReducedFrame (v w : Fin n → E) (u : Fin n → Fin n → ℝ) : Prop where
  nz : ∀ i, w i ≠ 0
  orth : ∀ i j, i ≠ j → inner ℝ (w i) (w j) = 0
  diag : ∀ i, u i i = 1
  lower : ∀ i j, j < i → u i j = 0
  upper : ∀ i j, i < j → |u i j| ≤ 1/2
  repr : ∀ j, v j = ∑ i, u i j • w i
  gap : ∀ i j : Fin n, j.val = i.val + 1 → Real.sqrt 3 / 2 * ‖w i‖ ≤ ‖w j‖

noncomputable def extendU (u : Fin n → Fin n → ℝ) (t : Fin n → ℝ) :
    Fin (n+1) → Fin (n+1) → ℝ :=
  Fin.cons (Fin.cons 1 t) (fun i => Fin.cons 0 (u i))

end Matrices
