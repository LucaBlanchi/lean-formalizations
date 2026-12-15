module

public import Matrices.AdelicAdditiveStabilizer
public import Matrices.AdelicAdditiveModulus
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def additiveFibre (μ : Measure (AdelicGL K n)) (f : AdelicGL K (n+1) → ℝ≥0∞)
    (s : AdelicGL K (n+1)) : ℝ≥0∞ :=
  ∫⁻ Y, (adelicImageVolume Y)⁻¹ *
    (∫⁻ u, f (s * additiveStabilizer u Y) ∂adelicVectorHaar K n) ∂μ

theorem additiveFibre_translate (μ : Measure (AdelicGL K n)) [μ.IsMulLeftInvariant]
    (f : AdelicGL K (n+1) → ℝ≥0∞) (s : AdelicGL K (n+1))
    (v : AdelicVector K n) (Z : AdelicGL K n) :
    additiveFibre μ f (s * additiveStabilizer v Z) =
      adelicImageVolume Z * additiveFibre μ f s := by
  let F (Y : AdelicGL K n) := (adelicImageVolume Y)⁻¹ *
    (∫⁻ u, f (s * additiveStabilizer u Y) ∂adelicVectorHaar K n)
  have he (Y : AdelicGL K n) :
      (adelicImageVolume Y)⁻¹ * (∫⁻ u, f (s * additiveStabilizer v Z * additiveStabilizer u Y)
        ∂adelicVectorHaar K n) = adelicImageVolume Z * F (Z*Y) := by
    have hh := lintegral_add_right_eq_self (μ:=adelicVectorHaar K n)
      (fun u => f (s * additiveStabilizer u (Z*Y))) (v ᵥ* Y.val)
    simp_rw [mul_assoc s,additiveStabilizer_mul]
    rw [hh]
    unfold F
    rw [adelicImageVolume_mul,ENNReal.mul_inv
      (Or.inr (adelicImageVolume_ne_top Y)) (Or.inr (adelicImageVolume_ne_zero Y)),
      ← mul_assoc,← mul_assoc,ENNReal.mul_inv_cancel (adelicImageVolume_ne_zero Z)
        (adelicImageVolume_ne_top Z),one_mul]
  change _ = _ * (∫⁻ Y, F Y ∂μ)
  unfold additiveFibre
  simp_rw [he]
  rw [lintegral_const_mul' _ _ (adelicImageVolume_ne_top Z),lintegral_mul_left_eq_self]

end
end Matrices
