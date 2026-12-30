module

public import Proofs.HaarGroup
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Haar
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : Submodule ℝ E} {x y z u v : E} {a b c d t r s L γ p η : ℝ}

open Real
def energy (A : Submodule ℝ E) (x : E) := ‖A.starProjection x‖^2

def axis (u v : E) (t : ℝ) := cos t • u + sin t • v

def reflect (u v : E) (t : ℝ) : Rot E :=
  Unitary.linearIsometryEquiv.symm (Submodule.reflection (ℝ ∙ axis u v t))

def dx (a b t : ℝ) := 2*(cos t*a+sin t*b)
def X (a b t : ℝ) := cos t*dx a b t-a
def Y (a b t : ℝ) := sin t*dx a b t-b
def Z (a b c t : ℝ) := c + (X a b t)^2-a^2

omit [FiniteDimensional ℝ E] in
theorem axis_norm (hu : ‖u‖=1) (hv : ‖v‖=1) (ho : ⟪u,v⟫=0) (t : ℝ) :
    ‖axis u v t‖ = 1 := by
  have hh : ‖axis u v t‖ ^2 = 1 := by
    simp only [axis,norm_add_sq_real,norm_smul,Real.norm_eq_abs,hu,hv,mul_one,sq_abs,
      real_inner_smul_left,real_inner_smul_right,ho,mul_zero,add_zero]
    exact Real.cos_sq_add_sin_sq _
  nlinarith [norm_nonneg (axis u v t)]

theorem reflect_act (hu : ‖u‖=1) (hv : ‖v‖=1) (ho : ⟪u,v⟫=0) (t : ℝ) (x : E) :
    act (reflect u v t) x = dx ⟪u,x⟫ ⟪v,x⟫ t • axis u v t - x := by
  have hh : act (reflect u v t) x = Submodule.reflection (ℝ ∙ axis u v t) x :=
    rfl
  rw [hh,Submodule.reflection_singleton_apply,axis_norm hu hv ho]
  simp [axis,dx,inner_add_left,real_inner_smul_left,two_smul,add_smul]
  module

end Haar

end ManovaMoments
