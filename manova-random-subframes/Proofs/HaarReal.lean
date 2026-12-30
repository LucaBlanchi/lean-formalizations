module

public import Proofs.HaarCost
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

variable {m n : ℕ}

def embed (e : OrthonormalBasis (Fin n) ℝ E) (x : Fin n → ℝ) :=
  ∑ i, x i • e i

variable (e : OrthonormalBasis (Fin n) ℝ E)

omit [FiniteDimensional ℝ E] in
theorem embed_sq (x : Fin n → ℝ) :
    ‖embed e x‖^2 = ∑ i, x i^2 := by
  rw [←e.sum_sq_inner_right]
  refine sum_congr rfl fun i _ => ?_
  rw [embed,inner_sum,sum_eq_single i]
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one,one_pow,mul_one]
  · intro j _ hj
    rw [real_inner_smul_right,e.orthonormal.inner_eq_zero (Ne.symm hj),mul_zero]
  simp

omit [FiniteDimensional ℝ E] in
theorem embed_mem {S : Finset (Fin n)} {x : Fin n → ℝ} (hx : ∀ i, i ∉ S → x i=0) :
    embed e x ∈ coords e S := by
  unfold embed
  refine Submodule.sum_mem _ (fun i _ => ?_)
  by_cases hi : i ∈ S
  · exact Submodule.smul_mem _ _ (coords_mem e hi)
  rw [hx i hi,zero_smul]
  exact Submodule.zero_mem _

theorem raw_apply (B : Submodule ℝ E) (T : Rot E) (z : Fin n → ℂ) (i : Fin (finrank ℝ B)) :
    ((raw e B T *ᵥ z) i).re = ⟪frame B i,act T (embed e fun j => (z j).re)⟫ := by
  simp only [mulVec,dotProduct,raw,of_apply,Complex.re_sum,Complex.mul_re,act,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    embed,map_sum,map_smul,inner_sum,real_inner_smul_right]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem raw_im (B : Submodule ℝ E) (T : Rot E) (z : Fin n → ℂ) (i : Fin (finrank ℝ B)) :
    ((raw e B T *ᵥ z) i).im = ⟪frame B i,act T (embed e fun j => (z j).im)⟫ := by
  simp only [mulVec,dotProduct,raw,of_apply,Complex.im_sum,Complex.mul_im,act,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    embed,map_sum,map_smul,inner_sum,real_inner_smul_right]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem raw_squared (B : Submodule ℝ E) (T : Rot E) (z : Fin n → ℂ) :
    squared (raw e B T *ᵥ z) = energy B (act T (embed e fun j => (z j).re))+
      energy B (act T (embed e fun j => (z j).im)) := by
  rw [squared,←frame_sum,←frame_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←raw_apply,←raw_im,Complex.sq_norm,Complex.normSq_apply,sq,sq]


end Haar

end ManovaMoments
