module
public import Proofs.Transport.Sides

@[expose] public noncomputable section
namespace JSJLocal.Transport
open Function Finset Filter
open scoped Classical

open Convexity
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}

theorem coboundary {z : Sim Z 3 → ℤ} (hz : Closed z) (H : Hom Z 3) :
    z (atTime H 1) - z (atTime H 0) =
    K z (side H 0) - K z (side H 1) + K z (side H 2) - K z (side H 3) := by
  have h0 : StdSimplex.equivIcc (.single 0) = (0 : unitInterval) := by
    rw [← StdSimplex.equivIcc_symm_zero, Equiv.apply_symm_apply]
  have h1 : StdSimplex.equivIcc (.single 1) = (1 : unitInterval) := by
    rw [← StdSimplex.equivIcc_symm_one, Equiv.apply_symm_apply]
  have e0 := hz (cell H 0)
  rw [endSide H 0 0 1 (by decide) (by decide),
      innerSide H 0 1 1 (by decide) (by decide),
      outer H 0 2 1 0 (by decide) (by decide),
      outer H 0 3 2 0 (by decide) (by decide),
      outer H 0 4 3 0 (by decide) (by decide),
      h1] at e0
  have e1 := hz (cell H 1)
  rw [outer H 1 0 0 0 (by decide) (by decide),
      innerSide H 1 2 2 (by decide) (by decide),
      outer H 1 3 2 1 (by decide) (by decide),
      outer H 1 4 3 1 (by decide) (by decide)] at e1
  have e2 := hz (cell H 2)
  rw [outer H 2 0 0 1 (by decide) (by decide),
      outer H 2 1 1 1 (by decide) (by decide),
      innerSide H 2 3 3 (by decide) (by decide),
      outer H 2 4 3 2 (by decide) (by decide)] at e2
  have e3 := hz (cell H 3)
  rw [outer H 3 0 0 2 (by decide) (by decide),
      outer H 3 1 1 2 (by decide) (by decide),
      outer H 3 2 2 2 (by decide) (by decide),
      endSide H 3 4 0 (by decide) (by decide),
      h0] at e3
  unfold K
  omega

end JSJLocal.Transport
