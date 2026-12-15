module

public import Matrices.PrimitiveShortProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


namespace Matrices
open Real
noncomputable section

def shortRadiusConstant (d : ℕ) := (2*shortProductCost d)^((d:ℝ)⁻¹)
def shortRadius (d : ℕ) (R s : ℝ) :=
  shortRadiusConstant d * R^(((d+1:ℕ):ℝ)⁻¹) * s^(-(d:ℝ)⁻¹)

theorem shortProductCost_pos (d : ℕ) : 0 < shortProductCost d := by
  unfold shortProductCost
  positivity

theorem shortRadiusConstant_pos (d : ℕ) : 0 < shortRadiusConstant d := by
  unfold shortRadiusConstant
  exact rpow_pos_of_pos (by positivity [shortProductCost_pos d]) _

theorem shortRadius_pos (d : ℕ) {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    0 < shortRadius d R s := by
  unfold shortRadius
  exact mul_pos (mul_pos (shortRadiusConstant_pos d) (rpow_pos_of_pos hR _)) (rpow_pos_of_pos hs _)

theorem shortRadius_le_radius {d : ℕ} (hd : 0 < d) {R s : ℝ} (hR : 1 ≤ R) (hs : 1 ≤ s) :
    shortRadius d R s ≤ shortRadiusConstant d * R := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he : (((d+1:ℕ):ℝ)⁻¹) ≤ 1 := by
    apply (inv_le_one₀ (by positivity : 0 < ((d+1:ℕ):ℝ))).mpr
    exact_mod_cast (show 1 ≤ d+1 by omega)
  have hpow : R^(((d+1:ℕ):ℝ)⁻¹) ≤ R := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hR he
  have hs' : s^(-(d:ℝ)⁻¹) ≤ 1 := by
    simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hs (neg_nonpos.mpr (inv_nonneg.mpr hd'.le))
  unfold shortRadius
  exact (mul_le_of_le_one_right (mul_nonneg (shortRadiusConstant_pos d).le
    (rpow_nonneg (zero_le_one.trans hR) _)) hs').trans (mul_le_mul_of_nonneg_left hpow (shortRadiusConstant_pos d).le)

theorem shortRadius_power {d : ℕ} (hd : 0 < d) {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    shortRadius d R s ^ d * (s * R^(((d+1:ℕ):ℝ)⁻¹)) = 2*shortProductCost d*R := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hc : shortRadiusConstant d ^ d = 2*shortProductCost d := by
    unfold shortRadiusConstant
    exact rpow_inv_natCast_pow (by positivity [shortProductCost_pos d]) hd.ne'
  have he : (-(d:ℝ)⁻¹)*(d:ℝ) = -1 := by field_simp
  have hsp : (s^(-(d:ℝ)⁻¹))^d = s⁻¹ := by
    rw [← rpow_natCast,← rpow_mul hs.le,he,rpow_neg_one]
  have hrp : (R^(((d+1:ℕ):ℝ)⁻¹))^d * R^(((d+1:ℕ):ℝ)⁻¹) = R := by
    rw [← pow_succ]
    exact rpow_inv_natCast_pow hR.le (by omega)
  unfold shortRadius
  rw [mul_pow,mul_pow,hc,hsp]
  calc
    _ = (2*shortProductCost d) *
        ((R^(((d+1:ℕ):ℝ)⁻¹))^d * R^(((d+1:ℕ):ℝ)⁻¹)) * (s*s⁻¹) := by ring
    _ = _ := by rw [hrp,mul_inv_cancel₀ hs.ne',mul_one]

theorem shortRadius_volume {d : ℕ} (hd : 0 < d) {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    R^(d+1) * shortRadius d R s ^ (d+1) =
      shortRadiusConstant d ^ (d+1) * R^(d+2) * s^(-((d+1:ℕ):ℝ)/(d:ℝ)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he : (-(d:ℝ)⁻¹)*((d+1:ℕ):ℝ) = -((d+1:ℕ):ℝ)/(d:ℝ) := by ring
  have hsp : (s^(-(d:ℝ)⁻¹))^(d+1) = s^(-((d+1:ℕ):ℝ)/(d:ℝ)) := by
    rw [← rpow_natCast,← rpow_mul hs.le,he]
  unfold shortRadius
  rw [mul_pow,mul_pow,hsp,rpow_inv_natCast_pow hR.le (by omega)]
  rw [show R^(d+2)=R^(d+1)*R by rw [← pow_succ]]
  ring

end
end Matrices
