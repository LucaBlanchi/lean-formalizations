module

public import Proofs.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {u p e : ℝ} {P : Mat ι}
def flowConstant (p u e : ℝ) :=
  (1+u)*((1-p)*(1+u*e)^2+p*(1+u))/((1-p)*u^2)

def projBudget (p u e : ℝ) := totalCost p u e * flowConstant p u e

theorem projBudget_nonneg (hu : 0 < u) (hp : 0 < p) (hq : p < 1) :
    0 ≤ projBudget p u e := by
  have := sub_pos.mpr hq
  unfold projBudget totalCost flowConstant offCost
  positivity

namespace Projection
variable (h : Projection P) (hu : 0 < u) (hp : 0 < p) (hq : p < 1) (he : 0 ≤ e)
include h hu hp hq he

theorem lower_projection [Nonempty ι] (hr : rt P = flux p u e * Fintype.card ι) :
    diagCost P (flux p u e) + offFourth P ≤ projBudget p u e * Fintype.card ι *
      (erasure p (projScale P u) - (1-u*load u e)) := by
  have hd : Density p := ⟨hp.le,hq.le⟩
  have hq' := sub_pos.mpr hq
  have hv := add_le_add (h.diagonal_control hu.le hd he) (h.off_control hu.le hd he hu hp hq)
  rw [←add_mul] at hv
  refine hv.trans ?_
  rw [projBudget,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ totalCost p u e by unfold totalCost offCost; positivity)
  have he' := h.fluct_est hu.le hd he
  rw [h.balance hu.le p,flux,volume] at hr
  rw [erasure_eq _ hp,h.proj_cross hu.le,sub_sub_sub_cancel_left]
  have hn : 0 < (Fintype.card ι:ℝ) := by positivity
  rw [mul_sub (Fintype.card ι:ℝ),mul_div_cancel₀ _ hn.ne']
  unfold flowConstant
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he' (mul_pos hq' hu).le,
    congrArg (fun z => z*u*(1+u)) hr]

end Projection
end ManovaMoments
