module

public import Proofs.NoiseThin
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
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

open Polynomial
def cols (F : Matrix κ ι ℂ) (S : Finset ι) := F.submatrix id (Subtype.val : S → ι)
def gram (F : Matrix κ ι ℂ) (S : Finset ι) := (cols F S)ᴴ * cols F S
def minor (F : Matrix κ ι ℂ) (S : Finset ι) := (gram F S).det.re
def volume (F : Matrix κ ι ℂ) (S : Finset ι) := log (minor F S)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem gram_entry (F : Matrix κ ι ℂ) (S : Finset ι) (i j : S) :
    gram F S i j = (Fᴴ*F) i j := rfl

omit [DecidableEq κ] in
theorem masked_minor (F : Matrix κ ι ℂ) (S T : Finset ι) :
    let A := F * mask 0 (bitsOf S)
    ((Aᴴ*A).submatrix (Subtype.val : T → ι) (Subtype.val : T → ι)).det =
      if T ⊆ S then (gram F T).det else 0 := by
  dsimp only
  split
  next h =>
    congr 1
    ext i j
    rw [gram_entry]
    simp [Matrix.mul_apply,mask,diagonal_apply,bitsOf,h i.property,h j.property,bit]
  next h =>
    obtain ⟨i,hi,hu⟩ := not_subset.mp h
    apply det_eq_zero_of_row_eq_zero ⟨i,hi⟩
    intro j
    simp [Matrix.mul_apply,mask,diagonal_apply,bitsOf,hu,bit]

omit [DecidableEq κ] in
theorem coeff_masked (F : Matrix κ ι ℂ) (S : Finset ι) (j : ℕ) :
    let A := F * mask 0 (bitsOf S)
    (det (1 + (X : ℂ[X]) • (Aᴴ*A).map C)).coeff j =
      ∑ T ∈ S.powersetCard j, (gram F T).det := by
  dsimp only
  rw [coeff_det_one_add_X_smul_eq_sum_minors]
  have he : S.powersetCard j = (layer ι j).filter (fun T => T ⊆ S) := by
    ext T; simp [mem_layer,mem_powersetCard,and_comm]
  rw [he,sum_filter]
  exact sum_congr rfl fun T _ => masked_minor F S T

theorem principal (F : Matrix κ ι ℂ) (hs : S.card=k) :
    (1+signal F (bitsOf S)).det.re = ∑ j ∈ range (k+1), inside (minor F) j S := by
  let A := F * mask 0 (bitsOf S)
  let P := det (1 + (X : ℂ[X]) • (Aᴴ*A).map C)
  have he : P.eval 1 = (1+signal F (bitsOf S)).det := by
    rw [signal,det_one_add_mul_comm]
    change P.eval 1 = (1+Aᴴ*A).det
    unfold P
    rw [eval_det,matPolyEquiv_eval_eq_map]
    congr 1
    ext i j
    generalize Aᴴ * A = M
    simp [one_apply,apply_ite (Polynomial.eval (1:ℂ))]
  have hd : P.natDegree ≤ k := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [show P.coeff j = _ from coeff_masked F S j]
    simp [powersetCard_eq_empty.mpr (hs ▸ hj)]
  rw [←he,eval_eq_sum_range' (Nat.lt_succ_of_le hd) 1,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [one_pow,mul_one,show P.coeff j = _ from coeff_masked F S j,Complex.re_sum]
  rfl


end Noise

end ManovaMoments
