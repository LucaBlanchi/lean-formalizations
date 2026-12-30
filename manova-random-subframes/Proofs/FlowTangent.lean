module

public import Proofs.BiasDynamics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Flow
open Filter Topology Bias
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P A : Mat ι} {γ p s C K R a : ℝ} {e u z t : ℂ} {b : Bits ι}

def diagDiff (A V : Mat ι) := ∑ i, 2*inner ℝ (A i i) (V i i)

omit [DecidableEq ι] in
theorem diag_diff (A V : Mat ι) :
    diagEnergy (A+V) - diagEnergy A = diagDiff A V + diagEnergy V := by
  simp only [diagEnergy,diagDiff,Matrix.add_apply,norm_add_sq_real,sum_add_distrib]
  ring

omit [DecidableEq ι] in
theorem diag_sum (A V : Mat ι) (D : ι → Mat ι) (q : ℝ) :
    q*diagDiff A V + (∑ k, diagDiff A (D k)) = diagDiff A ((q:ℂ) • V + ∑ k, D k) := by
  unfold diagDiff
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,←Complex.real_smul,
    inner_add_right,real_inner_smul_right,inner_sum,sum_add_distrib,mul_add,Finset.mul_sum]
  rw [sum_comm (f:=fun k i => 2 * inner ℝ (A i i) (D k i i))]
  simp only [mul_left_comm q]

theorem diag_deriv {f : ℝ → Mat ι} {V : Mat ι} (h : HasDerivAt f V s) :
    HasDerivAt (fun x => diagEnergy (f x)) (diagDiff (f s) V) s := by
  have he (i : ι) : HasDerivAt (fun x => f x i i) (V i i) s :=
    (Matrix.entryLinearMap ℝ ℂ i i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h
  exact HasDerivAt.fun_sum fun i _ => (he i).norm_sq

omit [DecidableEq ι] in
theorem diag_bound (A V : Mat ι) :
    diagDiff A V ≤ diagEnergy A + fro V := by
  have he (i : ι) : 2*inner ℝ (A i i) (V i i) ≤ ‖A i i‖^2 + ‖V i i‖^2 := by
    have hh := sq_nonneg ‖A i i - V i i‖
    rw [norm_sub_sq_real] at hh
    linarith
  have hd : diagEnergy V ≤ fro V := sum_le_sum fun i _ => single_le_sum
    (f:=fun j => ‖V i j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  apply le_trans _ (add_le_add le_rfl hd)
  rw [diagEnergy,diagEnergy,←sum_add_distrib]
  exact sum_le_sum fun i _ => he i

omit [DecidableEq ι] in
theorem support4 (x v : ℂ) : ‖x‖^4 + tangent4 x v ≤ ‖x+v‖^4 := by
  have hh := sq_nonneg (‖x+v‖^2-‖x‖^2)
  have he := norm_add_sq_real x v
  unfold tangent4
  linarith only [hh,congrArg (fun r => 2*‖x‖^2*r) he,
    mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖v‖)]

omit [DecidableEq ι] in
theorem cost_lower (A V : Mat ι) :
    diffCost A V ≤ Bias.cost (A+V)-Bias.cost A := by
  have he := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ)
    fun j _ => support4 (A i j) (V i j)
  simp only [sum_add_distrib,←Matrix.add_apply] at he
  rw [diffCost,Bias.cost,Bias.cost]
  change diagDiff A V + _ ≤ _
  unfold energy
  linarith only [he,diag_diff A V,diag_nonneg V]

theorem cost_bound (A V : Mat ι) (h : ‖A‖ ≤ C) :
    |diffCost A V| ≤ (4+2*C^2)*Bias.cost A + 3*fro V := by
  have hu (W : Mat ι) : diffCost A W ≤ (4+2*C^2)*Bias.cost A + 3*fro W := by
    apply le_trans _ (diff_bound A W h)
    unfold diffCost tangent4
    simp only [Matrix.add_apply,inner_add_right,real_inner_self_eq_norm_sq,
      mul_add,sum_add_distrib]
    apply add_le_add
    · exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by positivity)
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)
  have hl := hu (-V)
  simp only [diffCost,tangent4,Matrix.neg_apply,inner_neg_right,mul_neg,sum_neg_distrib,
    ←neg_add,fro,norm_neg] at hl
  exact abs_le.mpr ⟨neg_le.mp hl,hu V⟩


end Flow

end ManovaMoments
