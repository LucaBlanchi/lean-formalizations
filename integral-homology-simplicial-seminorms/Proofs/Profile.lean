module

public import Proofs.Periods
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace ZeroSeminorm

noncomputable section

open Real Filter Topology
open scoped ContDiff

/-- Smooth substitutes for cut-offs. The difference of the profiles at scales
one and R is bounded. The derivative of the omitted profile tends uniformly to zero. -/
def profile (r : Exponent) (R t : ℝ) : ℝ := (R^2 + t^2) ^ ((r:ℝ) / 2)

theorem profile_symm (r : Exponent) (R t : ℝ) : profile r R t = profile r t R := by
  simp only [profile, add_comm]

theorem profile_smooth (r : Exponent) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (profile r R) :=
  ((contDiff_const (c := R^2)).add (contDiff_id.pow 2)).rpow_const_of_ne
    (by intro x; change R^2 + x^2 ≠ 0; positivity)

theorem profile_differentiable (r : Exponent) (R t : ℝ) (h : 0 < R^2 + t^2) :
    HasDerivAt (profile r R) (t * r * (R^2+t^2)^((r:ℝ)/2-1)) t := by
  have ht : HasDerivAt (fun x : ℝ => R^2 + x^2) (2*t) t := by
    simpa [pow_two,two_mul] using (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_add (R^2))
  rw [show t * r = 2*t*((r:ℝ)/2) by ring]
  exact ht.rpow_const (Or.inl h.ne')

theorem profile_bound (r : Exponent) (R t D : ℝ) (hD : 0 < D) (h : D^2 ≤ R^2+t^2) :
    ‖deriv (profile r R) t‖ ≤ D ^ ((r:ℝ)-1) := by
  have hp := lt_of_lt_of_le (pow_pos hD 2) h
  have hlt : (r:ℝ)-1 ≤ 0 := sub_nonpos.mpr r.property.2.le
  have hrt : |t| ≤ √(R^2+t^2) := le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg R])
  have hr : 0 ≤ (r:ℝ) := r.property.1.le
  have ht : |t| * (r:ℝ) ≤ √(R^2+t^2) := (mul_le_of_le_one_right
    (abs_nonneg _) r.property.2.le).trans hrt
  rw [(profile_differentiable r R t hp).deriv,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_nonneg hr,abs_of_nonneg (Real.rpow_nonneg hp.le _)]
  refine (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hp.le _)).trans ?_
  have hd := le_sqrt_of_sq_le h
  refine le_trans ?_ (antitoneOn_rpow_Ioi_of_exponent_nonpos hlt hD (hD.trans_le hd) hd)
  dsimp only
  rw [sqrt_eq_rpow,← rpow_add hp,← rpow_mul hp.le]
  exact le_of_eq (congrArg (fun y : ℝ => (R^2+t^2) ^ y) (by ring))

theorem profile_slope (r : Exponent) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    ‖deriv (profile r R) t‖ ≤ R ^ ((r:ℝ)-1) :=
  profile_bound r R t R hR (le_add_of_nonneg_right (sq_nonneg _))

theorem profile_lip (r : Exponent) {R : ℝ} (hR : 1 ≤ R) (t s : ℝ) :
    |profile r R t - profile r R s| ≤ |t-s| := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := profile r R) (C := 1) (fun x _ => (profile_smooth r hp).differentiable
      (by simp) x)
    (fun x _ => (profile_slope r hp x).trans
      (rpow_le_one_of_one_le_of_nonpos hR (sub_nonpos.mpr r.property.2.le)))
    (Set.mem_univ s) (Set.mem_univ t)
  simpa only [Real.norm_eq_abs,one_mul] using h

theorem profile_difference (r : Exponent) {R : ℝ} (hR : 1 ≤ R) (t : ℝ) :
    |profile r 1 t - profile r R t| ≤ |1-R| := by
  have ht (x : ℝ) (hx : x ∈ Set.Ici (1:ℝ)) : 1^2 ≤ t^2 + x^2 :=
    le_trans (pow_le_pow_left₀ zero_le_one hx 2) (le_add_of_nonneg_left (sq_nonneg _))
  have h := (convex_Ici (𝕜 := ℝ) (1:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := profile r t) (C := 1)
    (fun x hx => (profile_differentiable r t x
      (lt_of_lt_of_le (pow_pos zero_lt_one 2) (ht x hx))).differentiableAt)
    (fun x hx => by simpa only [one_rpow] using profile_bound r t x 1 zero_lt_one (ht x hx))
    (Set.mem_Ici.mpr hR) (Set.mem_Ici.mpr le_rfl)
  rw [profile_symm r 1,profile_symm r R]
  simpa only [Real.norm_eq_abs,one_mul] using h

theorem profile_asymptotic (r : Exponent) {j : ℝ} (hj : 1 ≤ j) (t : ℝ) :
    |profile r 1 (j+t) - j ^ (r:ℝ)| ≤ |t| + 1 := by
  have hj' : 0 ≤ j := zero_le_one.trans hj
  have h1 := profile_lip r le_rfl (j+t) j
  have h2 := profile_lip r hj 1 0
  rw [add_sub_cancel_left] at h1
  have he : profile r j 0 = j ^ (r:ℝ) := by
    unfold profile
    rw [zero_pow (by decide : 2 ≠ 0), add_zero, ← rpow_natCast_mul hj']
    congr 1
    push_cast
    ring
  rw [← profile_symm r 1, he, sub_zero,abs_one] at h2
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

end
end ZeroSeminorm
