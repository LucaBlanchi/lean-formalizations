module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section


namespace Matrices
open Module Submodule

variable {E I : Type*} [AddCommGroup E] [Module ℝ E] {L : Submodule ℤ E} {v : I → E}
    (hv : LinearIndependent ℝ v) (hs : span ℤ (Set.range v) = L)

/-- A real-independent generating family is an integral basis of the lattice. -/
noncomputable def frameIntBasis : Basis I ℤ L :=
  (Basis.span (hv.restrict_scalars (R := ℤ) (by    simpa only [zsmul_eq_mul, mul_one] using (Int.cast_injective (α := ℝ))))).map (LinearEquiv.ofEq _ _ hs)

@[simp] theorem frameIntBasis_apply (i : I) : (frameIntBasis hv hs i : E) = v i := by
  rw [frameIntBasis, Basis.map_apply, Basis.span_apply]
  rfl

@[simp] theorem coe_frameIntBasis : L.subtype ∘ frameIntBasis hv hs = v :=
  funext (frameIntBasis_apply hv hs)

end Matrices
