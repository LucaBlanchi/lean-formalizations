module

public import Proofs.OperatorPlane
public import Proofs.OperatorDiagonal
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

def regular (i : ι) (A : Matrix ι ι ℝ) (η : ℝ) :=
  (plane i)ᴴ * A * plane i + η • 1

def direction (i : ι) (A P : Matrix ι ι ℝ) : ι → ℝ :=
  (coord i ᵥ* A) ᵥ* (plane i*P)

omit [DecidableEq ι] in
theorem form_add (hA : A.IsHermitian) (v w : ι → ℝ) :
    form A (v+w) = form A v + 2*(v ⬝ᵥ A *ᵥ w) + form A w := by
  have hh : w ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ w := by
    have he := dotProduct_transpose_mulVec A w v
    have hs := hA.eq
    rw [conjTranspose_eq_transpose_of_trivial] at hs
    rw [hs] at he; exact he
  unfold form;rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,hh];ring

theorem expand {η : ℝ} {P : Matrix ι ι ℝ} (i : ι) (hA : A.IsHermitian)
    (hd : Pᴴ * regular i A η * P = diagonal x) (v : ι → ℝ) :
    form A (position i (P *ᵥ v)) + η*form 1 (P *ᵥ v) =
      A i i + ∑ j, (2*direction i A P j*v j+x j*(v j)^2) := by
  have hh : form (diagonal x) v = form A (plane i *ᵥ (P *ᵥ v)) + η*form 1 (P *ᵥ v) := by
    rw [←hd,pull_form,regular]
    have he (B : Matrix ι ι ℝ) (w : ι → ℝ) :
        form (B+η • 1) w = form B w + η*form 1 w := by
      unfold form
      rw [add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
    rw [he,pull_form]
  have hw : form (diagonal x) v = ∑ j, x j*(v j)^2 := by
    refine sum_congr rfl fun j _ => ?_
    rw [mulVec_diagonal];ring
  have ht : coord i ⬝ᵥ A *ᵥ (plane i *ᵥ (P *ᵥ v)) = direction i A P ⬝ᵥ v := by
    rw [direction,mulVec_mulVec v (plane i) P,dotProduct_mulVec,dotProduct_mulVec]
  rw [position,form_add hA,form_coord,ht,sum_add_distrib,←hw,hh]
  rw [dotProduct,Finset.mul_sum]
  simp only [mul_assoc]
  ring

end Operator

end ManovaMoments
