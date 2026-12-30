module

public import Proofs.OperatorShift
public import Proofs.OperatorStack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Operator
open Filter Topology
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {A B D W : Matrix ι ι ℝ} {x y : ι → ℝ} {t s a d : ℝ} {f : ℝ → ℝ}

theorem left_vec {P Q : Matrix ι ι ℝ} (h : Q*P=1) : LeftInverse Q.mulVec P.mulVec := by
  intro v
  rw [mulVec_mulVec,h,one_mulVec]

theorem simultaneous (hA : PosDef A) (hB : PosDef B) :
    ∃ (P Q : Matrix ι ι ℝ) (a b : ι → ℝ),
      P*Q=1 ∧ Q*P=1 ∧ (∀ i, 0<a i) ∧ (∀ i, 0<b i) ∧
      Pᴴ*A*P=diagonal a ∧ Pᴴ*B*P=diagonal b := by
  obtain ⟨U,hu⟩ := square_factor (hA.add hB).posSemidef
  have hh : IsUnit U := isUnit_of_mul_isUnit_right (show IsUnit (Uᴴ*U) by
    rw [←hu];exact (hA.add hB).isUnit)
  have hl := Matrix.nonsing_inv_mul U (Matrix.isUnit_iff_isUnit_det U |>.mp hh)
  have hr := Matrix.mul_nonsing_inv U (Matrix.isUnit_iff_isUnit_det U |>.mp hh)
  obtain ⟨V,a,hv,hv',ha⟩ := spectral (hA.conjTranspose_mul_mul_same (left_vec hr).injective).1
  let P := U⁻¹*V
  let Q := Vᴴ*U
  have h1 : P*Q=1 := by
    rw [show P=U⁻¹*V from rfl,show Q=Vᴴ*U from rfl,Matrix.mul_assoc,←Matrix.mul_assoc V,hv',
      Matrix.one_mul,hl]
  have h2 : Q*P=1 := by
    unfold Q P;rw [Matrix.mul_assoc,←Matrix.mul_assoc U,hr,Matrix.one_mul,hv]
  have he : Pᴴ*(A+B)*P=1 := by
    have hu' : U*P=V := by unfold P;rw [←Matrix.mul_assoc,hr,Matrix.one_mul]
    rw [hu,←Matrix.mul_assoc Pᴴ Uᴴ U,←conjTranspose_mul U P,hu',Matrix.mul_assoc,hu',hv]
  have he' : Pᴴ*A*P=diagonal a := by
    unfold P
    rw [conjTranspose_mul,Matrix.mul_assoc Vᴴ,←Matrix.mul_assoc _ U⁻¹,Matrix.mul_assoc Vᴴ,
      ha,←Matrix.mul_assoc Vᴴ,←Matrix.mul_assoc Vᴴ,hv,Matrix.one_mul,Matrix.mul_assoc,hv,Matrix.mul_one]
  let b := fun i => 1-a i
  have hb : Pᴴ*B*P=diagonal b := by
    rw [Matrix.mul_add,Matrix.add_mul,he'] at he
    rw [eq_sub_iff_add_eq'.mpr he,←diagonal_one,diagonal_sub]
  refine ⟨P,Q,a,b,h1,h2,?_,?_,he',hb⟩
  · have hh' := hA.conjTranspose_mul_mul_same (left_vec h2).injective
    rwa [he',posDef_diagonal_iff] at hh'
  have hh' := hB.conjTranspose_mul_mul_same (left_vec h2).injective
  rwa [hb,posDef_diagonal_iff] at hh'

end Operator

end ManovaMoments
