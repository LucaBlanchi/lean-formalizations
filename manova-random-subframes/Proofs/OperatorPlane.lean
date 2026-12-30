module

public import Proofs.OperatorSupport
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

def plane (i : ι) := (1:Matrix ι ι ℝ) - vecMulVec (coord i) (fun _ => 1)
def position (i : ι) (v : ι → ℝ) := coord i + plane i *ᵥ v

theorem plane_apply (i : ι) (v : ι → ℝ) :
    plane i *ᵥ v = v - (∑ j, v j) • coord i := by
  rw [plane,sub_mulVec,one_mulVec]
  congr 1;ext j
  simp [mulVec,dotProduct,vecMulVec_apply,Finset.sum_mul,mul_comm]

theorem plane_sum (i : ι) (v : ι → ℝ) : ∑ j, (plane i *ᵥ v) j = 0 := by
  rw [plane_apply]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,←mul_sum,sum_coord,mul_one,sub_self]

theorem position_sum (i : ι) (v : ι → ℝ) : ∑ j, position i v j = 1 := by
  simp only [position,Pi.add_apply,sum_add_distrib,plane_sum,sum_coord,add_zero]

theorem position_coord (i j : ι) : position i (coord j) = coord j := by
  rw [position,plane_apply,sum_coord,one_smul,add_sub_cancel]

omit [DecidableEq ι] in
theorem pull_form (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    form (Bᴴ * A * B) v = form A (B *ᵥ v) := by
  rw [form,form,←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,conjTranspose_eq_transpose_of_trivial,
    vecMul_transpose]

omit [DecidableEq ι] in
theorem psd_from_form (h : A.IsHermitian) (ha : ∀ v, 0 ≤ form A v) : PosSemidef A :=
  PosSemidef.of_dotProduct_mulVec_nonneg h (by simpa [form] using ha)

theorem Supports.restrict (h : Supports f x A B) (i : ι) :
    PosSemidef ((plane i)ᴴ * A * plane i) ∧ PosSemidef ((plane i)ᴴ * B * plane i) := by
  have hh (t) (ht : 0 ≤ t) (v) : 0 ≤ form A (plane i *ᵥ v) + t*form B (plane i *ᵥ v) := by
    simpa [plane_sum] using h.bound t ht (plane i *ᵥ v)
  constructor
  · apply psd_from_form (isHermitian_conjTranspose_mul_mul _ h.left)
    intro v;rw [pull_form];simpa using hh 0 le_rfl v
  apply psd_from_form (isHermitian_conjTranspose_mul_mul _ h.right)
  intro v;rw [pull_form]
  by_contra! hneg
  have ha : 0 ≤ form A (plane i *ᵥ v) := by simpa using hh 0 le_rfl v
  have hw := hh (-(form A (plane i *ᵥ v)+1) / form B (plane i *ᵥ v))
    (div_nonneg_of_nonpos (neg_nonpos.mpr (add_nonneg ha zero_le_one)) hneg.le) v
  rw [div_mul_cancel₀ _ hneg.ne] at hw
  linarith

end Operator

end ManovaMoments
