module

public import Proofs.SingleDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem leverage2_star (B : Matrix κ ι ℂ) (b : Bits ι) : (leverage2 B b)ᴴ=leverage2 B b := by
  simp [leverage2]

theorem leverage_sq (B : Matrix κ ι ℂ) (b : Bits ι) :
    leverage B b * mask 0 b * leverage B b + leverage2 B b = leverage B b := by
  have he := congrArg (fun Z => Bᴴ*Z*W B b*B) (W_right B b)
  simp only [ridge,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.mul_assoc] at he
  simp only [leverage,leverage2,conjTranspose_mul,(W_pos B b).isHermitian.eq,Matrix.mul_assoc]
  rwa [add_comm]

theorem leverage2_sq (B : Matrix κ ι ℂ) (b : Bits ι) :
    PosSemidef (leverage2 B b - leverage2 B b * mask 0 b * leverage2 B b) := by
  let P := W B b*B
  have he : P*mask 0 b*Pᴴ = W B b-W B b*W B b := by
    have hh := congrArg (fun Z => Z*W B b) (W_right B b)
    simp only [ridge,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc] at hh
    simp only [P,conjTranspose_mul,(W_pos B b).isHermitian.eq,Matrix.mul_assoc]
    exact eq_sub_of_add_eq' hh
  have hv : PosSemidef (1-P*mask 0 b*Pᴴ) := by
    rw [he,sub_sub_eq_add_sub,add_sub_right_comm]
    have h := posSemidef_conjTranspose_mul_self (W B b)
    rw [(W_pos B b).isHermitian.eq] at h
    exact (W_contraction B b).add h
  have ha := hv.conjTranspose_mul_mul_same P
  simpa only [leverage2,P,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_assoc] using ha

def bitsOf (S : Finset ι) : Bits ι := fun i => decide (i∈S)

omit [Fintype ι] [DecidableEq ι] in
theorem conj_flip {A : Mat ι} (h : Aᴴ=A) (i j : ι) : A j i = conj (A i j) := by
  exact (congrArg (fun X : Mat ι => X j i) h).symm

theorem mask_square_sum {A : Mat ι} (h : Aᴴ=A) (S : Finset ι) (i : ι) :
    ((A*mask 0 (bitsOf S)*A) i i).re = ∑ j ∈ S, ‖A i j‖^2 := by
  rw [Matrix.mul_apply,Complex.re_sum,←Finset.sum_subset (subset_univ S)]
  · refine sum_congr rfl fun j hj => ?_
    rw [mask,mul_diagonal,conj_flip h i j]
    simp [bitsOf,bit,hj,Complex.mul_conj];rw [Complex.normSq_eq_norm_sq]
  · intro j _ hj
    simp [mask,mul_diagonal,bitsOf,bit,hj]

omit [Fintype ι] in
theorem bits_mem {S : Finset ι} {i : ι} (h : i ∈ S) : bitsOf S i=true := by simp [bitsOf,h]

theorem row_budget (B : Matrix κ ι ℂ) (S : Finset ι) (i : ι) (hi : i ∈ S) :
    (∑ j ∈ S.erase i, ‖leverage B (bitsOf S) i j‖^2) + (leverage2 B (bitsOf S) i i).re ≤
    hole B (bitsOf S) i := by
  let b := bitsOf S
  have he := congrArg (fun A : Mat ι => (A i i).re) (leverage_sq B (bitsOf S))
  rw [Matrix.add_apply,Complex.add_re,mask_square_sum (leverage_star B _),
    ←Finset.add_sum_erase _ _ hi] at he
  have hm : leverage B b i i = (val B (W B b) B i:ℂ) := coord_re (W_pos _ _).posSemidef B i
  dsimp [b] at hm
  rw [hm,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_re] at he
  unfold hole
  linarith [sq_nonneg (1-val B (W B (bitsOf S)) B i)]

theorem positive_v (B : Matrix κ ι ℂ) (b : Bits ι) (i : ι) :
    0 ≤ (leverage2 B b i i).re := by
  rw [leverage2,diag_gram,Complex.ofReal_re]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem drop_range (B : Matrix κ ι ℂ) (S : Finset ι) (i : ι) (hi : i ∈ S) :
    0 ≤ dropGain B (bitsOf S) i ∧ dropGain B (bitsOf S) i ≤ 1 := by
  have hp := (hole_range B _ i (bits_mem hi)).1
  unfold dropGain
  refine ⟨div_nonneg (positive_v _ _ _) hp.le,(div_le_one hp).2 ?_⟩
  exact (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)).trans (row_budget B S i hi)

def pairCost (B : Matrix κ ι ℂ) (b : Bits ι) (i j : ι) :=
  3*‖leverage B b i j‖^2 + ‖leverage2 B b i j‖^2

theorem pair_budget (B : Matrix κ ι ℂ) (S : Finset ι) (i : ι) (hi : i ∈ S) :
    (∑ j ∈ S.erase i, pairCost B (bitsOf S) i j) ≤ 3 * hole B (bitsOf S) i := by
  have he := (Complex.nonneg_iff.mp ((leverage2_sq B (bitsOf S)).diag_nonneg (i:=i))).1
  rw [Matrix.sub_apply,Complex.sub_re,mask_square_sum (leverage2_star B _),
    ←Finset.add_sum_erase _ _ hi] at he
  simp only [pairCost,sum_add_distrib,← Finset.mul_sum]
  linarith [sq_nonneg ‖leverage2 B (bitsOf S) i i‖,positive_v B (bitsOf S) i,row_budget B S i hi]

end ManovaMoments
