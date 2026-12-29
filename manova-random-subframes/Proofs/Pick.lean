module

public import Proofs.Hartley
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def picked (U : Mat ι) (S : Finset ι) : Matrix S ι ℂ :=
  U.submatrix (fun i => (i:ι)) id
def centre (U : Mat ι) (S : Finset ι) :=
  off ((S.card:ℝ)/Fintype.card ι) ((picked U S)ᴴ * picked U S)
def direction (U : Mat ι) (k : ι) : Mat ι :=
  of fun i j => conj (U k i)*U k j - if i=j then ((1/(Fintype.card ι:ℝ):ℝ):ℂ) else 0

def fit (B : Mat ι) := diagEnergy B + offFourth B
def grad (B V : Mat ι) :=
  (∑ i, 2*inner ℝ (B i i) (V i i)) +
    (∑ i, ∑ j, if i=j then 0 else tangent4 (B i j) (V i j))

theorem picked_orth {U : Mat ι} (h : U * Uᴴ = 1) (S : Finset ι) :
    picked U S * (picked U S)ᴴ = 1 := by
  ext i j
  change (U * Uᴴ) i.val j.val = _
  simp only [h,one_apply,Subtype.val_inj]

theorem centre_sum (U : Mat ι) (S : Finset ι) :
    centre U S = ∑ k ∈ S, direction U k := by
  ext i j
  simp only [centre,off,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,one_apply,Matrix.mul_apply,
    picked,conjTranspose_apply,submatrix_apply,Complex.star_def,id_eq,Matrix.sum_apply,direction,of_apply,
    sum_sub_distrib,sum_const,nsmul_eq_mul,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_one]
  rw [sum_subtype S (p:=fun x => x ∈ S) (fun _ => Iff.rfl) (fun k => conj (U k i) * U k j)]
  split <;> ring

theorem dir_sum [Nonempty ι] {U : Mat ι} (h : U*Uᴴ=1) :
    ∑ k, direction U k = 0 := by
  have hh : Uᴴ * U = 1 := mul_eq_one_comm.mp h
  have hn : (Fintype.card ι:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext i j
  have he := congrArg (fun M => M i j) hh
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,one_apply] at he
  simp only [Matrix.sum_apply,direction,of_apply,sum_sub_distrib,he,sum_const,card_univ,nsmul_eq_mul,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
  split <;> simp [hn]

theorem centre_fro [Nonempty ι] {U : Mat ι} (h : U * Uᴴ=1) (S : Finset ι) :
    fro (centre U S) ≤ (Fintype.card ι:ℝ) := by
  have ht := picked_orth h S
  let Z := picked U S
  have hs : Projection (Zᴴ*Z) := by
    constructor
    · rw [conjTranspose_mul,conjTranspose_conjTranspose]
    rw [←Matrix.mul_assoc,Matrix.mul_assoc Zᴴ Z,show Z*Zᴴ=1 from ht,Matrix.mul_one]
  have hn : 0 < (Fintype.card ι:ℝ) := by positivity
  let γ := (S.card:ℝ)/Fintype.card ι
  have he : rt (Zᴴ*Z) = γ*Fintype.card ι := by
    rw [rt,trace_mul_comm,show Z*Zᴴ=1 from ht,←rt,rt_one,Fintype.card_coe]
    exact (div_mul_cancel₀ _ hn.ne').symm
  rw [centre,hs.fro_shift he]
  exact mul_le_of_le_one_left hn.le (by nlinarith [sq_nonneg (γ-1/2)])

theorem grad_sum (B : Mat ι) (V : ι → Mat ι) (T : Finset ι) :
    ∑ k ∈ T, grad B (V k) = grad B (∑ k ∈ T, V k) := by
  unfold grad
  rw [sum_add_distrib,sum_comm,sum_comm (s:=T)]
  congr 1
  · apply sum_congr rfl;intro i _
    rw [Matrix.sum_apply,inner_sum,Finset.mul_sum]
  apply sum_congr rfl;intro i _
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  by_cases hij : i=j
  · simp [hij]
  simp only [ite_eq_right hij,tangent4,Matrix.sum_apply,inner_sum,Finset.mul_sum]

theorem grad_neg (B : Mat ι) : grad B (-B) ≤ 0 := by
  apply add_nonpos
  · refine sum_nonpos fun i _ => ?_
    rw [Matrix.neg_apply,inner_neg_right,real_inner_self_eq_norm_sq]
    nlinarith
  refine sum_nonpos fun i _ => sum_nonpos fun j _ => ?_
  split
  · exact le_rfl
  rw [tangent4,Matrix.neg_apply,inner_neg_right,real_inner_self_eq_norm_sq]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (sq_nonneg _))

end ManovaMoments
