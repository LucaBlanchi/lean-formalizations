module

public import Proofs.HaarCoords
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

variable {m n k : ℕ} {ε : ℝ} {e : OrthonormalBasis (Fin n) ℝ E} {T : Rot E}

theorem raw_entry (e : OrthonormalBasis (Fin n) ℝ E) (B : Submodule ℝ E) (T : Rot E)
    (i j : Fin n) : ((raw e B T)ᴴ * raw e B T) i j =
      (⟪B.starProjection (act T (e i)),B.starProjection (act T (e j))⟫:ℂ) := by
  simp only [Matrix.mul_apply,conjTranspose_apply,raw,of_apply,Complex.star_def,Complex.conj_ofReal,
    ←Complex.ofReal_mul,←Complex.ofReal_sum]
  have hw (l : Fin (finrank ℝ B)) :
      ⟪frame B l,act T (e i)⟫ = ⟪B.starProjection (act T (e i)),frame B l⟫ := by
    rw [real_inner_comm (frame B l) (B.starProjection _),projected_inner (frame_mem ..)]
  simp_rw [hw,←projected_inner (frame_mem B _) (act T (e j))]
  exact congrArg Complex.ofReal ((stdOrthonormalBasis ℝ B).sum_inner_mul_inner
    (B.orthogonalProjectionOnto _) (B.orthogonalProjectionOnto _))

theorem diagonal_bounds (h : Good (coords e) B γ ε a b c k T) (i : Fin n) :
    γ-ε ≤ energy B (act T (e i)) ∧ energy B (act T (e i)) ≤ γ+ε := by
  have hh := inside (h.1 i i) (coords_mem e (i:=i) (by simp))
  simpa only [e.orthonormal.norm_eq_one,one_pow,mul_one] using hh

theorem entry_bounds (h : Good (coords e) B γ ε a b c k T)
    {i j : Fin n} (hij : i ≠ j) : ‖((raw e B T)ᴴ * raw e B T) i j‖ ≤ 2*ε := by
  rw [raw_entry,Complex.norm_real,Real.norm_eq_abs,abs_le]
  have hh := inside (h.1 i j) ((coords e {i,j}).add_mem
    (coords_mem e (i:=i) (by simp)) (coords_mem e (i:=j) (by simp)))
  have he : ‖e i+e j‖^2 = 2 := by
    rw [norm_add_sq_real,e.orthonormal.inner_eq_zero hij,
      e.orthonormal.norm_eq_one,e.orthonormal.norm_eq_one]
    norm_num
  have hi := diagonal_bounds h i
  have hj := diagonal_bounds h j
  rw [he,energy,show act T (e i+e j)=act T (e i)+act T (e j) from map_add T.val _ _,
    map_add,norm_add_sq_real] at hh
  unfold energy at hi hj
  constructor <;> linarith


end Haar

end ManovaMoments
