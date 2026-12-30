module

public import Proofs.Numerals
public import Proofs.Profile
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

def diagCost {ι : Type} [Fintype ι] (P : Mat ι) (γ : ℝ) :=
  ∑ i, ‖P i i - γ‖^2

attribute [local instance] eightAtLeastTwo in
def offCost (p u e : ℝ) :=
  8 * fac p u e ^ 4 * (1+u)^2/(p*(1-p)*u^2) + 8*(1+fac p u e)^2*residual p u e^2

attribute [local instance] twoAtLeastTwo in
def totalCost (p u e : ℝ) :=
  2*fac p u e^2+2*residual p u e^2 + offCost p u e

variable {ι : Type} [Fintype ι] [DecidableEq ι] {u p e : ℝ} {P : Mat ι}

omit [DecidableEq ι] in
theorem fro_scale (A : Mat ι) (x : ℝ) : fro ((x:ℂ) • A) = x^2 * fro A := by
  simp only [fro,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,Finset.mul_sum]

namespace Projection
variable (h : Projection P) (hu : 0 ≤ u) (hp : Density p) (he : 0 ≤ e)
include h hu hp he

theorem fro_control :
    fro ((fac p u e:ℂ) • bar P p u - P) ≤ residual p u e^2 * fluct P p u e := by
  rw [h.mean_residual hu hp he,fro_scale]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (fro_mul _ _).trans ((mul_le_of_le_one_left
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (projected h.star h.idem))).trans (h.drift_cost hu hp e))

theorem diagonal_control :
    diagCost P (flux p u e) ≤ (2*fac p u e^2+2*residual p u e^2)*fluct P p u e := by
  let c := fac p u e
  let R := (c:ℂ) • bar P p u - P
  have hh (i : ι) :
      ‖P i i - flux p u e‖^2 ≤ 2*c^2*E p (fun b => (leave P u i b-e)^2) + 2*‖R i i‖^2 := by
    have hu' : ‖bar P p u i i - volume p u e‖^2 ≤ E p (fun b => (leave P u i b-e)^2) := by
      rw [h.bar_diag hu,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      have hv : E p (fun b => volume p u (leave P u i b))-volume p u e =
          E p (fun b => volume p u (leave P u i b)-volume p u e) := by rw [E_sub,E_const]
      rw [hv]
      exact (E_sq hp _).trans (E_mono hp fun b => volume_lip hp hu he (h.leave_range hu i b).1)
    have hd : P i i - flux p u e = (c:ℂ)*(bar P p u i i-volume p u e) - R i i := by
      rw [flux_fac hu hp he,Complex.ofReal_mul]
      simp only [R,c,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
      ring
    rw [hd]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    have hf := sq_nonneg (‖(c:ℂ)*(bar P p u i i-volume p u e)‖ - ‖R i i‖)
    have hj := mul_le_mul_of_nonneg_left hu' (sq_nonneg c)
    rw [←sq_abs c,←Real.norm_eq_abs,←Complex.norm_real,←mul_pow,←norm_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hj
    nlinarith
  refine (sum_le_sum (s:=univ) (fun i _ => hh i)).trans ?_
  have hR : ∑ i, ‖R i i‖^2 ≤ residual p u e^2 * fluct P p u e := by
    apply le_trans _ (h.fro_control hu hp he)
    exact sum_le_sum fun i _ => single_le_sum (f:=fun j => ‖R i j‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  change 2*fac p u e^2 * fluct P p u e + _ ≤ _
  linarith

theorem off_control (hu' : 0 < u) (hp' : 0 < p) (hq : p < 1) :
    offFourth P ≤ offCost p u e * fluct P p u e := by
  let c := fac p u e
  let R := (c:ℂ) • bar P p u - P
  have hc : 0 < c := fac_pos hp hu he
  have hh (i j : ι) :
      (if i=j then 0 else ‖P i j‖^4) ≤ 8*c^4*(if i=j then 0 else ‖bar P p u i j‖^4) +
        8*(1+c)^2*‖R i j‖^2 := by
    split_ifs
    · simp; positivity
    have hr : ‖P i j - (c:ℂ)*bar P p u i j‖ = ‖R i j‖ := by
      rw [norm_sub_rev];rfl
    have hw : ‖R i j‖ ≤ 1+c := by
      rw [←hr]
      refine (norm_sub_le _ _).trans (add_le_add ((entry P i j).trans (projected h.star h.idem)) ?_)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
      exact mul_le_of_le_one_right hc.le (h.bar_entry hu hp i j)
    have hj := two_fourth (P i j) ((c:ℂ)*bar P p u i j)
    rw [hr,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,mul_pow] at hj
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg ‖R i j‖)]
  have he' : offFourth P ≤ 8*c^4*offFourth (bar P p u) + 8*(1+c)^2*fro R := by
    unfold offFourth fro
    simp only [Finset.mul_sum,←sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => hh i j
  apply he'.trans
  rw [offCost,add_mul]
  have h0 := sub_pos.mpr hq
  have hg := (le_div_iff₀ (by positivity : 0 < p*(1-p)*u^2)).mpr
    (show offFourth (bar P p u)*(p*(1-p)*u^2) ≤ (1+u)^2 * fluct P p u e by rw [mul_comm];exact h.off_cost hu hp e)
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 8*c^4)).trans_eq
    unfold c;ring
  exact (mul_le_mul_of_nonneg_left (h.fro_control hu hp he) (by positivity : 0 ≤ 8*(1+c)^2)).trans_eq
    (mul_assoc _ _ _).symm

end Projection
end ManovaMoments
