module

public import Proofs.Expect
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p γ : ℝ} {A : Mat ι}

theorem projected (ha : Aᴴ = A) (he : A*A = A) : ‖A‖ ≤ 1 := by
  have hh : ‖Aᴴ * A‖ = ‖A‖ * ‖A‖ := CStarRing.norm_star_mul_self
  rw [ha,he] at hh
  nlinarith

theorem off_bound (h : Flat γ A) (hg : Density γ) : ‖off γ A‖ ≤ 1 := by
  have h1 := projected h.1 h.2.1
  have h2 : ‖(1:Mat ι) - A‖ ≤ 1 := projected (by simp [h.1])
    (by rw [sub_mul,one_mul,mul_sub,h.2.1,mul_one,sub_self,sub_zero])
  have e : off γ A = (1-γ:ℂ) • A - (γ:ℂ) • (1-A) := by
    rw [off,sub_smul,one_smul,smul_sub];abel
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hg.2),
    abs_of_nonneg hg.1]
  nlinarith [hg.1,hg.2]

theorem mask_bound (hp : Density p) (b : Bits ι) : ‖mask p b‖ ≤ 1 := by
  rw [mask,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  simp only [bit]
  cases b i <;> simp [←Complex.ofReal_one,←Complex.ofReal_sub,
    abs_of_nonneg (sub_nonneg.mpr hp.2),abs_of_nonneg hp.1] <;> linarith [hp.1,hp.2]

theorem col_bound (A : Mat ι) (x : ι → ℂ) :
    ∑ i, ‖(A *ᵥ x) i‖^2 ≤ ‖A‖^2 * ∑ i, ‖x i‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (l2_opNorm_mulVec A ((EuclideanSpace.equiv ι ℂ).symm x)) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
  exact h

theorem col (A : Mat ι) (j : ι) : ∑ i, ‖A i j‖^2 ≤ ‖A‖^2 := by
  simpa [mulVec_single,Pi.single_apply,apply_ite norm,ite_pow] using col_bound A (Pi.single j 1)

theorem row (A : Mat ι) (i : ι) : ∑ j, ‖A i j‖^2 ≤ ‖A‖^2 := by
  simpa [l2_opNorm_conjTranspose] using col Aᴴ i

theorem entry (A : Mat ι) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  have hh := (single_le_sum (f:=fun i => ‖A i j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans (col A j)
  nlinarith [norm_nonneg A]

def fro (A : Mat ι) := ∑ i, ∑ j, ‖A i j‖^2

theorem fro_mul (A B : Mat ι) : fro (A*B) ≤ ‖A‖^2 * fro B := by
  unfold fro
  conv_lhs => rw [sum_comm]
  conv_rhs => rhs; rw [sum_comm]
  rw [mul_sum]
  exact sum_le_sum (fun j _ => col_bound A (fun i => B i j))

def resolvent (A B : Mat ι) (z : ℂ) : Mat ι := (∑' t : ℕ, (z • (A*B))^t)*A

variable {B : Mat ι} {z : ℂ}

theorem converges (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hz : ‖z‖ ≤ 1/2) :
    Summable fun t : ℕ => (z • (A*B))^t := by
  apply summable_geometric_of_norm_lt_one
  rw [norm_smul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb))) (by linarith)

theorem resolvent_eq (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hz : ‖z‖ ≤ 1/2) :
    resolvent A B z = A + z • (A * B * resolvent A B z) := by
  have h := converges ha hb hz
  have h' := h.tsum_eq_zero_add
  simp only [pow_zero,pow_succ',h.tsum_mul_left] at h'
  unfold resolvent
  conv_lhs => rw [h']
  simp only [add_mul,one_mul,Matrix.smul_mul,Matrix.mul_assoc]

theorem resolvent_bound (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hz : ‖z‖ ≤ 1/2) :
    ‖resolvent A B z‖ ≤ 2 := by
  have he := (norm_add_le A (z • (A * B * resolvent A B z)))
  rw [←resolvent_eq ha hb hz,norm_smul] at he
  have hm := (norm_mul_le (A*B) (resolvent A B z)).trans (mul_le_of_le_one_left
    (norm_nonneg _) ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb)))
  linarith [mul_le_mul hz hm (norm_nonneg _) (by norm_num)]

theorem resolvent_right (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hz : ‖z‖ ≤ 1/2) :
    resolvent A B z = A + z • (resolvent A B z * B * A) := by
  have h := converges ha hb hz
  have h' := h.tsum_eq_zero_add
  simp only [pow_zero,pow_succ,h.tsum_mul_right] at h'
  unfold resolvent
  conv_lhs => rw [h']
  simp only [add_mul,one_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]

theorem resolvent_delta {C : Mat ι} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (hc : ‖C‖ ≤ 1) (hz : ‖z‖ ≤ 1/2) :
    resolvent A B z - resolvent A C z =
      z • (resolvent A B z * (B-C) * resolvent A C z) := by
  rw [mul_sub,sub_mul,smul_sub,sub_eq_sub_iff_add_eq_add]
  conv_lhs => lhs;rw [resolvent_right ha hb hz]
  conv_lhs => rhs;arg 2;lhs;lhs;rw [resolvent_right ha hb hz]
  conv_rhs => rhs;rw [resolvent_eq ha hc hz]
  conv_rhs => lhs;arg 2;rhs;rw [resolvent_eq ha hc hz]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul,smul_add]
  abel

end ManovaMoments
