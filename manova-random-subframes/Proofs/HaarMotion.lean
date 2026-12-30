module

public import Proofs.HaarPolynomial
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

theorem projected_inner (ha : u ∈ A) (x : E) : ⟪u,A.starProjection x⟫=⟪u,x⟫ := by
  rw [←A.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr ha]

theorem projected_zero (hb : v ∈ Aᗮ) : A.starProjection v = 0 := by
  simpa using Aᗮ.starProjection_orthogonal_apply_eq_zero hb

theorem reflected (ha : u ∈ A) (hb : v ∈ Aᗮ) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (n : ℕ) (x : E) (t : ℝ) :
    let y := act (reflect u v t) x
    energy A y ^ n * ⟪u,y⟫ * ⟪v,y⟫ = poly n ⟪u,x⟫ ⟪v,x⟫ (energy A x) t := by
  let y := act (reflect u v t) x
  have ho : ⟪u,v⟫=0 := hb u ha
  have ho' : ⟪v,u⟫=0 := by rw [real_inner_comm,ho]
  have hx : ⟪u,y⟫ = X ⟪u,x⟫ ⟪v,x⟫ t := by
    unfold y
    rw [reflect_act hu hv ho]
    simp [axis,inner_sub_right,inner_add_right,real_inner_smul_right,ho,
      hu,X,mul_comm]
  have hy : ⟪v,y⟫ = Y ⟪u,x⟫ ⟪v,x⟫ t := by
    unfold y
    rw [reflect_act hu hv ho]
    simp [axis,inner_sub_right,inner_add_right,real_inner_smul_right,ho',
      hv,Y,mul_comm]
  have he : energy A y = Z ⟪u,x⟫ ⟪v,x⟫ (energy A x) t := by
    unfold y
    rw [energy,reflect_act hu hv ho,axis,map_sub,map_smul,map_add,map_smul,map_smul,
      projected_zero hb,Submodule.starProjection_eq_self_iff.mpr ha,smul_zero,add_zero,
      norm_sub_sq_real,real_inner_smul_left,real_inner_smul_left,projected_inner ha]
    simp only [norm_smul,Real.norm_eq_abs,hu,mul_one,mul_pow,sq_abs,Z,energy,X]
    ring
  dsimp only
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (· ^ n) he) hx) hy

end Haar

end ManovaMoments
