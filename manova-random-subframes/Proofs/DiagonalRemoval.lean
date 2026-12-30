module

public import Proofs.Normalize
public import Proofs.EnergyFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem squared_difference (x y : κ → ℂ) (hx : squared x ≤ 1) (hy : squared y ≤ 1) :
    (squared x-squared y)^2 ≤ 4*squared (fun j => x j-y j) := by
  let a := fun j => ‖x j‖-‖y j‖
  let b := fun j => ‖x j‖+‖y j‖
  have he : squared x-squared y = ∑ j, a j*b j := by
    rw [squared,squared,←sum_sub_distrib]
    exact sum_congr rfl fun j _ => by unfold a b;ring
  have ha : ∑ j, a j^2 ≤ squared (fun j => x j-y j) := by
    refine sum_le_sum fun j _ => ?_
    rw [←sq_abs (a j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le ..) _
  have hb : ∑ j, b j^2 ≤ 4 := by
    calc
      _ ≤ ∑ j, (2*‖x j‖^2+2*‖y j‖^2) := by
        exact sum_le_sum fun j _ => by unfold b;nlinarith [sq_nonneg (‖x j‖-‖y j‖)]
      _ ≤ _ := by
        rw [sum_add_distrib,←mul_sum,←mul_sum];unfold squared at *;linarith
  rw [he,mul_comm (4:ℝ)]
  exact (sum_mul_sq_le_sq_mul_sq univ a b).trans (mul_le_mul ha hb
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))

theorem diagonal_removal (F : Matrix κ ι ℂ) (γ : ℝ) (hg : 0 < γ) (hg' : γ ≤ 1)
    (h : PosDef (F*Fᴴ)) (hf : ∀ i, (Fᴴ*F) i i=1) :
    diagCost (rowProjection F) γ ≤ 4*deviation γ F := by
  obtain ⟨Z,hz,he,hh⟩ := polar F h hg hg
  rw [div_self hg.ne',Real.sqrt_one,Complex.ofReal_one,one_smul,one_mul] at hh
  let Y := (Real.sqrt γ:ℂ) • F
  have hy (i) : squared (fun j => Y j i) = γ := by
    apply Complex.ofReal_injective
    rw [←diag_gram]
    unfold Y
    rw [scaled_gram F hg.le,Matrix.smul_apply,hf,smul_eq_mul,mul_one]
  have hw : ‖Zᴴ*Z‖ ≤ 1 := projected (by simp) (by
    rw [←Matrix.mul_assoc,Matrix.mul_assoc Zᴴ Z,hz,Matrix.mul_one])
  rw [←he,←hh,sqm_cols,diagCost,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi : squared (fun j => Z j i) ≤ 1 := by
    have hu := (entry _ i i).trans hw
    rw [diag_gram,Complex.norm_real,Real.norm_eq_abs] at hu
    exact (le_abs_self _).trans hu
  rw [diag_gram,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hm := squared_difference (fun j => Z j i) (fun j => Y j i) hi ((hy i).le.trans hg')
  rw [hy i] at hm
  exact hm

end ManovaMoments
