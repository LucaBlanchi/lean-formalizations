module

public import Proofs.PaleyField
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

structure Conference (Q : Mat ι) : Prop extends Bias.Phases Q where
  sq : Q*Q = ((Fintype.card ι:ℂ)-1) • (1:Mat ι)

def H : Mat J := of fun i j =>
  match i, j with
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some i, some j => χ (j-i)

theorem χ_swap (u v : K) : χ (u-v) = χ (v-u) := by rw [←χ_neg,neg_sub]

theorem H_symm (i j : J) : H i j = H j i := by
  cases i <;> cases j <;> simp [H,χ_swap]

theorem H_real (i j : J) : conj (H i j)=H i j := by
  cases i <;> cases j <;> simp [H,χ_conj]

theorem H_sign {i j : J} (h : i ≠ j) : H i j = 1 ∨ H i j = -1 := by
  cases i <;> cases j <;> simp [H] at *
  exact χ_dichotomy (sub_ne_zero.mpr (Ne.symm h))

theorem H_diag (i : J) : H i i = 0 := by cases i <;> simp [H,χ_zero]

theorem H_hermitian : Hᴴ=H := by ext i j;rw [conjTranspose_apply,Complex.star_def,H_real,H_symm]

theorem H_dot (i j : J) (h : i ≠ j) : ∑ k, H i k*H j k = 0 := by
  rw [Fintype.sum_option]
  cases i <;> cases j <;> simp [H,χ_shift] at *
  rw [correlation h,add_neg_cancel]

theorem H_norm (i : J) : ∑ k, H i k*H i k = (Fintype.card J:ℂ)-1 := by
  rw [←add_sum_erase _ _ (mem_univ i),H_diag,zero_mul,zero_add]
  have hh (k : J) (hk : k ∈ univ.erase i) : H i k*H i k = 1 := by
    rcases H_sign (Ne.symm (mem_erase.mp hk).1) with hz|hz <;> simp [hz]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,order]
  norm_num

theorem H_good : Conference H := by
  refine ⟨⟨H_hermitian,H_diag,fun i j h => ?_⟩,?_⟩
  · rcases H_sign h with hz|hz <;> simp [hz]
  ext i j
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  simp_rw [H_symm _ j]
  by_cases h : i=j
  · subst j;rw [H_norm,one_apply_eq,mul_one]
  rw [H_dot _ _ h,one_apply_ne h,mul_zero]


end Paley

end ManovaMoments
