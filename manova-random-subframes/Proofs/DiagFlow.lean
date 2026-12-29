module

public import Proofs.DiagMove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {P : Mat ι} {u e s : ℝ}

namespace Projection
variable (h : Projection P) (hu : 0 ≤ u) (he : 0 ≤ e) (he' : e ≤ 1) (hs : s < 1)
include h hu he he' hs

theorem single_flow (b : Bits ι) (i : ι) :
    (1-s)*diagSpeed P s u e b i + updates (fun c => diagTerm (Y P u c) e c i) b ≤
      diagBudget u * diagTerm (Y P u b) e b i + ‖residue (Y P u b) u e b i i‖^2 +
      u^2 * ∑ k, edgeCost (Y P u b) i k := by
  by_cases hi : b i = true
  · have hh (k : ι) : update b k true i = true := by
      by_cases h : i=k <;> simp [h,hi]
    have hc := sum_nonneg (s:=univ) (fun k _ => edgeCost_pos (Y P u b) i k)
    simp only [diagSpeed,diagTerm,dormant,hi,updates,hh,ite_true,mul_zero,sub_zero,sum_const_zero,add_zero,zero_add]
    positivity
  have hi' : b i = false := by simpa using hi
  refine (add_le_add le_rfl (h.diag_updates hu e b i hi')).trans ?_
  rw [←add_assoc]
  apply add_le_add _ le_rfl
  simp only [diagSpeed,diagTerm,dormant,hi',Bool.false_eq_true,ite_false]
  have hg := congrArg Complex.re (h.transport_y hu hs e b i i)
  simp only [Complex.add_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.neg_re,Complex.neg_im,neg_zero] at hg
  have hk : (1-s)*slopeE s u e = -(beta u e*(e*(1-e))) :=
    mul_div_cancel₀ _ (sub_pos.mpr hs).ne'
  let x := (Y P u b i i).re
  let r := residue (Y P u b) u e b i i
  have ht := scalar_diag hu he he' (h.y_diag hu b i).1 (h.y_diag hu b i).2 r.re
  have hr := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm r) 2
  rw [sq_abs] at hr
  rw [h.flip_self hu b i hi']
  change _ ≤ diagBudget u * (x-e)^2 + ‖r‖^2
  have heq : (1-s)*((evolve P s u e b i i).re-slopeE s u e) +
      ((∑ k, (alter P u b k i i).re)-(-beta u x*x^2)) =
      -beta u e*x+r.re+beta u e*(e*(1-e))+beta u x*x^2 := by
    unfold x r;linarith
  unfold x at *
  linarith only [ht,hr,congrArg (fun z => 2*((Y P u b i i).re-e)*z) heq]

theorem diag_flow (b : Bits ι) :
    (1-s)*(∑ i, diagSpeed P s u e b i) + updates (fun c => defect (Y P u c) e c) b ≤
      (diagBudget u+u^4)*defect (Y P u b) e b + u^2*offFourth (Y P u b) := by
  have hh := sum_le_sum (s:=univ) fun i _ => h.single_flow hu he he' hs b i
  simp only [sum_add_distrib,←Finset.mul_sum,updates_sum] at hh
  have ht : ∑ i, ‖residue (Y P u b) u e b i i‖^2 ≤ u^4*defect (Y P u b) e b := by
    apply le_trans _ (h.residue_fro hu he b)
    exact sum_le_sum fun i _ => single_le_sum (f:=fun j => ‖residue (Y P u b) u e b i j‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
  refine hh.trans ?_
  rw [add_mul]
  exact add_le_add (add_le_add le_rfl ht) le_rfl

end Projection
end ManovaMoments
