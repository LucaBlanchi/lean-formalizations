module

public import Proofs.NoiseProject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Noise
open Filter Topology Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n j k : ℕ} {γ p e ρ d : ℝ} {S T : Finset ι}
variable {F : Matrix κ ι ℂ}

variable {α : Type} [Fintype α] [DecidableEq α] {u : α → ι}

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] [DecidableEq α] in
theorem blocks (F : Matrix κ ι ℂ) (h : Growth S T u) :
    let A := F.submatrix id u
    let B := cols F S
    (gram F T).submatrix h.relabel h.relabel =
      fromBlocks (Aᴴ*A) (Aᴴ*B) (Bᴴ*A) (gram F S) := by
  ext (i|i) (j|j) <;> rfl

omit [Fintype ι] [Fintype α] [DecidableEq α] in
theorem complement (F : Matrix κ ι ℂ) (S : Finset ι) (u : α → ι) :
    let A := F.submatrix id u
    let B := cols F S
    Aᴴ*A - Aᴴ*B*(gram F S)⁻¹*(Bᴴ*A) = (residual F S).submatrix u u := by
  dsimp only
  rw [residual,submatrix_mul _ _ _ id _ bijective_id,
    submatrix_mul Fᴴ _ _ id _ bijective_id,submatrix_id_id,conjTranspose_submatrix,
    R,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype ι] in
theorem expansion (h : Growth S T u) (hs : PosDef (gram F S)) :
    (gram F T).det = (gram F S).det * ((residual F S).submatrix u u).det := by
  let := hs.isUnit.invertible
  rw [←det_submatrix_equiv_self h.relabel,blocks F h,det_fromBlocks₂₂,invOf_eq_nonsing_inv,
    complement]

omit [Fintype ι] [DecidableEq κ] in
theorem minor_real (hs : PosDef (gram F S)) : (minor F S:ℂ) = (gram F S).det := by
  refine Complex.ext ?_ ?_
  · rfl
  exact (Complex.pos_iff.mp hs.det_pos).2

omit [Fintype ι] in
theorem minor_one (hs : PosDef (gram F S)) {i : ι} (hi : i∉S) :
    minor F (insert i S) = minor F S * dist F S i := by
  rw [minor,expansion (growth_one hi) hs,←minor_real hs,det_unique,submatrix_apply,
    ←dist_eq hs,←Complex.ofReal_mul,Complex.ofReal_re]

omit [Fintype ι] in
theorem minor_two (hs : PosDef (gram F S)) {i l : ι} (hi : i∉S) (hl : l∉S)
    (hil : i ≠ l) :
    minor F (insert i (insert l S)) =
      minor F S * (dist F S i * dist F S l - ‖residual F S i l‖^2) := by
  rw [minor,expansion (growth_two hi hl hil) hs,←minor_real hs,
    ←det_submatrix_equiv_self finTwoEquiv,det_fin_two]
  change ((minor F S:ℂ) * (residual F S l l * residual F S i i -
    residual F S l i * residual F S i l)).re = _
  rw [←dist_eq hs,←dist_eq hs,←(residual_star hs).apply l i,Complex.star_def,
    mul_comm (conj _),Complex.mul_conj,Complex.sq_norm,←Complex.ofReal_mul,
    ←Complex.ofReal_sub,←Complex.ofReal_mul,Complex.ofReal_re,mul_comm (dist F S l)]


end Noise

end ManovaMoments
