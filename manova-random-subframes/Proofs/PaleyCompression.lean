module

public import Proofs.PaleyDouble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Paley
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s t x y ρ a δ R : ℝ} {z : ℂ} {Q : Mat ι}

def repeatRows (ι : Type) [DecidableEq ι] : Matrix (ι ⊕ ι) ι ℂ :=
  of fun i j => if Sum.elim id id i=j then 1 else 0

theorem repeated_product (ι : Type) [Fintype ι] [DecidableEq ι] :
    (repeatRows ι)ᴴ * repeatRows ι = (2:ℂ) • (1:Mat ι) := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  rw [sum_eq_single i,sum_eq_single i]
  · by_cases h : i=j
    · subst j;norm_num [repeatRows]
    simp [repeatRows,h]
  · intro j _ hj;simp [repeatRows,hj]
  · simp
  · intro j _ hj;simp [repeatRows,hj]
  simp

theorem repeated_entry (M : Mat ι) (i j : ι ⊕ ι) :
    (repeatRows ι * M * (repeatRows ι)ᴴ) i j = M (Sum.elim id id i) (Sum.elim id id j) := by
  simp [Matrix.mul_apply,repeatRows]

theorem Conference.entry_double (h : Conference Q) :
    entrySquare (double Q) - 1 = repeatRows ι * (entrySquare Q - 1) * (repeatRows ι)ᴴ := by
  ext i j
  rw [repeated_entry]
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [entrySquare,double,one_apply]
    | inr j =>
      by_cases hh : i=j
      · subst j;simp [entrySquare,double,one_apply,h.diag]
      simp [entrySquare,double,one_apply,hh]
  | inr i =>
    cases j with
    | inr j => simp [entrySquare,double,one_apply]
    | inl j =>
      by_cases hh : i=j
      · subst j;simp [entrySquare,double,one_apply,h.diag]
      simp [entrySquare,double,one_apply,hh]

theorem Conference.transform_double (h : Conference Q) (x : ℝ) :
    transformed (double Q) x = transformed Q x := by
  have he : -(x:ℂ)/(Fintype.card ι+Fintype.card ι)*2 = -((x:ℂ)/Fintype.card ι) := by
    rw [←two_mul,div_mul_eq_mul_div,←neg_div,mul_comm _ (2:ℂ)]
    exact mul_div_mul_left _ _ (by norm_num)
  rw [transformed,transformed,h.entry_double,Fintype.card_sum,Nat.cast_add,
    sub_eq_add_neg,←neg_smul,Matrix.mul_assoc,←Matrix.mul_smul,det_one_add_mul_comm,
    Matrix.smul_mul,Matrix.mul_assoc,repeated_product,Matrix.mul_smul,Matrix.mul_one,
    smul_smul,←neg_div,he,neg_smul]
  simp only [sub_eq_add_neg]


end Paley

end ManovaMoments
