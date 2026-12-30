module

public import Proofs.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace CG
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {A : Mat ι} {K ρ η : ℝ} {x y u v p r b : ι → ℂ}

def pair (x y : ι → ℂ) := (star x ⬝ᵥ y).re
def cost (A : Mat ι) (x : ι → ℂ) := pair x (A *ᵥ x)

theorem swap (x y : ι → ℂ) : pair x y = pair y x := by
  simp only [pair,dotProduct,Complex.re_sum,Pi.star_apply,Complex.star_def,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  exact sum_congr rfl fun _ _ => by ring

theorem adj (A : Matrix ι κ ℂ) (x : ι → ℂ) (y : κ → ℂ) :
    pair x (A *ᵥ y) = pair (Aᴴ *ᵥ x) y := by
  rw [pair,pair,dotProduct_mulVec,star_mulVec,conjTranspose_conjTranspose]

theorem symm (ha : A.IsHermitian) (x y : ι → ℂ) : pair x (A *ᵥ y) = pair y (A *ᵥ x) := by
  rw [adj,ha.eq,swap]

theorem pair_sq (x : ι → ℂ) : pair x x = squared x := by
  simp only [pair,dotProduct,Complex.re_sum,Pi.star_apply,Complex.star_def,squared]
  exact sum_congr rfl fun _ _ => by rw [mul_comm,Complex.mul_conj,Complex.sq_norm,Complex.ofReal_re]

theorem pair_pos (x : ι → ℂ) : 0 ≤ pair x x := by
  rw [pair_sq]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem pair_ne (hx : x ≠ 0) : 0 < pair x x := by
  rw [pair_sq]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

theorem pair_sub (x y z : ι → ℂ) : pair x (y-z) = pair x y-pair x z := by
  rw [pair,pair,pair,dotProduct_sub,Complex.sub_re]

theorem pair_add (x y z : ι → ℂ) : pair x (y+z) = pair x y+pair x z := by
  rw [pair,pair,pair,dotProduct_add,Complex.add_re]

theorem pair_scale (x y : ι → ℂ) (t : ℝ) :
    pair x ((t:ℂ) • y) = t*pair x y := by
  rw [pair,pair,dotProduct_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,sub_zero]

theorem pair_sub' (x y z : ι → ℂ) : pair (y-z) x = pair y x-pair z x := by
  rw [swap,pair_sub,swap x y,swap x z]

theorem pair_add' (x y z : ι → ℂ) : pair (y+z) x = pair y x+pair z x := by
  rw [swap,pair_add,swap x y,swap x z]

theorem pair_scale' (x y : ι → ℂ) (t : ℝ) :
    pair ((t:ℂ) • y) x = t*pair y x := by
  rw [swap,pair_scale,swap]


end CG

end ManovaMoments
