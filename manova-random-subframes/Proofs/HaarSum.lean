module

public import Proofs.HaarMotion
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

def frame (A : Submodule ℝ E) (i : Fin (finrank ℝ A)) : E :=
  stdOrthonormalBasis ℝ A i

theorem frame_mem (A : Submodule ℝ E) (i : Fin (finrank ℝ A)) : frame A i ∈ A :=
  (stdOrthonormalBasis ℝ A i).2

theorem frame_unit (A : Submodule ℝ E) (i : Fin (finrank ℝ A)) : ‖frame A i‖ = 1 :=
  (stdOrthonormalBasis ℝ A).orthonormal.norm_eq_one i

theorem frame_sum (A : Submodule ℝ E) (x : E) :
    ∑ i, ⟪frame A i,x⟫^2 = energy A x := by
  simp_rw [←projected_inner (frame_mem A _) x]
  exact (stdOrthonormalBasis ℝ A).sum_sq_inner_right (A.orthogonalProjectionOnto x)

theorem energy_complement (A : Submodule ℝ E) (hx : ‖x‖=1) :
    energy Aᗮ x = 1-energy A x := by
  have hh := A.norm_sq_eq_add_norm_sq_starProjection x
  rw [hx,one_pow] at hh
  unfold energy;linarith

theorem slope_sum (A : Submodule ℝ E) (n : ℕ) (hx : ‖x‖=1) :
    ∑ i, ∑ j, slope n ⟪frame A i,x⟫ ⟪frame Aᗮ j,x⟫ (energy A x) 0 =
      2*((finrank ℝ E:ℝ)+2*n)*energy A x^(n+1) -
      2*((finrank ℝ A:ℝ)+2*n)*energy A x^n := by
  simp only [slope_zero]
  let a i := ⟪frame A i,x⟫^2
  let b j := ⟪frame Aᗮ j,x⟫^2
  have hw : ∑ i, ∑ j, (a i*b j) = energy A x*energy Aᗮ x := by
    simp only [a,b,←mul_sum,←sum_mul,frame_sum]
  simp only [sum_sub_distrib,←mul_sum,mul_assoc]
  have hn : (finrank ℝ A:ℝ)+finrank ℝ Aᗮ = finrank ℝ E := by
    exact_mod_cast A.finrank_add_finrank_orthogonal
  have ht : (n:ℝ)*energy A x^(n-1)*energy A x = n*energy A x^n := by
    cases n <;> simp [pow_succ,mul_assoc]
  simp only [←mul_sum,a,b] at hw
  rw [←hn,pow_succ]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,frame_sum,
    energy_complement A hx] at *
  rw [hw]
  linear_combination -4*(1-energy A x)*ht

end Haar

end ManovaMoments
