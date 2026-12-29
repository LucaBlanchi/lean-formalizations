module

public import Proofs.EdgeFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {P : Mat ι} {u e s : ℝ}

def diagTerm (Z : Mat ι) (e : ℝ) (b : Bits ι) (i : ι) := dormant b i (((Z i i).re-e)^2)
def diagSpeed (P : Mat ι) (s u e : ℝ) (b : Bits ι) (i : ι) :=
  dormant b i (2*((Y P u b i i).re-e)*((evolve P s u e b i i).re-slopeE s u e))
def diagBudget (u : ℝ) := 1+2*(u^2+u)

theorem scalar_diag {x : ℝ} (hu : 0 ≤ u) (he : 0 ≤ e) (he' : e ≤ 1) (hx : 0 ≤ x)
    (hx' : x ≤ 1) (r : ℝ) :
    2*(x-e)*(-beta u e*x+r+beta u e*(e*(1-e))+beta u x*x^2) ≤ diagBudget u*(x-e)^2+r^2 := by
  have ha : |beta u x - beta u e| ≤ u^2*|x-e| := by rw [abs_sub_comm];exact beta_lip hu he hx
  have hh : |(beta u x-beta u e)*x^2 + beta u e*(x-e)*(x+e-1)| ≤ (u^2+u)*|x-e| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (beta_ge hu he),abs_of_nonneg (sq_nonneg x),add_mul (u^2)]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx hx')).trans ha)
      ((mul_le_of_le_one_right (by apply mul_nonneg (beta_ge hu he) (abs_nonneg _))
        (abs_le.mpr ⟨by linarith, by linarith⟩)).trans
        (mul_le_mul_of_nonneg_right (beta_le hu he) (abs_nonneg _)))
  have ht := mul_le_mul_of_nonneg_left hh (abs_nonneg (x-e))
  rw [←abs_mul,←mul_assoc (|x-e|),mul_comm (|x-e|),mul_assoc (u^2+u),←sq,sq_abs] at ht
  have hg := (le_abs_self _).trans ht
  unfold diagBudget
  linarith only [hg,sq_nonneg (x-e-r)]

namespace Projection
variable (h : Projection P) (hu : 0 ≤ u)
include h hu

theorem flip_self (b : Bits ι) (i : ι) (hi : b i=false) :
    (alter P u b i i i).re = -beta u (Y P u b i i).re*((Y P u b i i).re)^2 := by
  have he : Y P u b i i = ((Y P u b i i).re:ℂ) := by
    apply Complex.ext
    · rfl
    exact (Complex.nonneg_iff.mp (h.y_pos hu _).diag_nonneg).2.symm
  rw [h.flip hu,rate,dormant,ite_eq_right (by simp [hi])]
  nth_rw 2 [he];nth_rw 3 [he]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.neg_re,Complex.ofReal_im,Complex.neg_im]; ring

theorem alter_diag (b : Bits ι) (i k : ι) :
    (alter P u b k i i).re ^ 2 ≤ u^2*‖Y P u b i k‖^4 := by
  have hh := (Complex.abs_re_le_norm _).trans (h.alter_le hu b k i i)
  rw [h.y_symm hu b i k,Complex.norm_conj] at hh
  have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at he
  exact he.trans_eq (by ring)

theorem diag_updates (e : ℝ) (b : Bits ι) (i : ι) (hi : b i = false) :
    updates (fun c => diagTerm (Y P u c) e c i) b ≤
      2*((Y P u b i i).re-e)*((∑ k, (alter P u b k i i).re)-(alter P u b i i i).re) +
      u^2 * ∑ k, edgeCost (Y P u b) i k := by
  have ht : (∑ k, (alter P u b k i i).re)-(alter P u b i i i).re =
      ∑ k, if i=k then 0 else (alter P u b k i i).re := by
    rw [←sum_ite_eq i (fun k => (alter P u b k i i).re) (s:=univ) |>.trans (ite_eq_left (mem_univ i)),
      ←sum_sub_distrib]
    apply sum_congr rfl;intro k _;split <;> simp
  rw [ht,Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  by_cases hk : i=k
  · subst k
    simp [diagTerm,dormant,hi,edgeCost];exact sq_nonneg _
  simp only [diagTerm,dormant,hi,update_of_ne hk,Bool.false_eq_true,ite_false,ite_eq_right hk,edgeCost]
  have ha := h.alter_diag hu b i k
  rw [alter,Complex.sub_re] at *
  linarith

end Projection
end ManovaMoments
