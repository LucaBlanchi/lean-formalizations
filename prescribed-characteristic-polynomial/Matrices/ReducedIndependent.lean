module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section


namespace Matrices

/-- Adjoining the projection direction to independent lifts preserves independence. -/
theorem reduced_independent {K E F : Type*} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    {n : ℕ} (p : E →ₗ[K] F) {x : E} (hx : x ≠ 0) (hpx : p x = 0)
    {v : Fin n → E} (hv : LinearIndependent K (p ∘ v)) :
    LinearIndependent K (Fin.cons x v : Fin (n+1) → E) := by
  apply (LinearIndependent.of_comp p hv).finCons
  intro h
  exact hx (Submodule.disjoint_def.mp (Submodule.range_ker_disjoint hv)
    x h (LinearMap.mem_ker.mpr hpx))

end Matrices
