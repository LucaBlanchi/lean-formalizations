module

public import AiMath.QuantumHammingTransportSupport

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

theorem inverseRemainingTime_le_self {d s : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) :
    inverseRemainingTime d s ≤ s := by
  have hq := inverseRemainingTime_nonneg (s:=s) hd
  have he := inverseRemainingTime_identity (d:=d) (s:=s)
  nlinarith [mul_nonneg hq hd]

theorem inverseRemainingTime_lower {d s : ℝ} (hd : 0 ≤ d) (hs : 0 < s) :
    s^2/(d+s) ≤ inverseRemainingTime d s := by
  have hq := inverseRemainingTime_nonneg (s:=s) hd
  have hu := inverseRemainingTime_le_self hd hs.le
  have he := inverseRemainingTime_identity (d:=d) (s:=s)
  apply (div_le_iff₀ (show 0 < d+s by linarith)).2
  nlinarith [mul_nonneg hq (sub_nonneg.mpr hu)]

theorem inverseRemainingTime_antitone_parameter {d D s : ℝ}
    (hd : 0 ≤ d) (hD : d ≤ D) (hs : 0 ≤ s) :
    inverseRemainingTime D s ≤ inverseRemainingTime d s := by
  let u := inverseRemainingTime d s
  let v := inverseRemainingTime D s
  have hu : 0 ≤ u := inverseRemainingTime_nonneg hd
  have hv : 0 ≤ v := inverseRemainingTime_nonneg (le_trans hd hD)
  have heU : u*(u+d)=s^2 := inverseRemainingTime_identity
  have heV : v*(v+D)=s^2 := inverseRemainingTime_identity
  by_contra hh
  have huv : u < v := lt_of_not_ge hh
  have hprod := mul_pos (sub_pos.mpr huv) (show 0 < v+u+d by linarith)
  have hparam := mul_nonneg hv (sub_nonneg.mpr hD)
  nlinarith

/-- Actual support clearance from a conservative bias bound D. -/
theorem zeroExtendedTransportProfile_clearance {n b t x p q D : ℝ} {F : ℝ → ℝ}
    (ht : t < p) (hD : |b| ≤ D)
    (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hne : zeroExtendedTransportProfile n b F t x ≠ 0) :
    x ≤ (n-|b|)/2-(p-t)^2/(D+(p-t)) := by
  have hs : 0 < p-t := sub_pos.mpr ht
  have hbound := (zeroExtendedTransportProfile_support ht hband hne).2
  have hlo := inverseRemainingTime_lower (le_trans (abs_nonneg b) hD) hs
  have hanti := inverseRemainingTime_antitone_parameter (abs_nonneg b) hD hs.le
  linarith

/-- A fixed squared-scale margin, before any use of grid sampling. -/
theorem zeroExtendedTransportProfile_squared_margin {n b t x p q D L : ℝ}
    {F : ℝ → ℝ} (ht : t < p) (hD : |b| ≤ D) (hDpos : 0 < D)
    (hsD : p-t ≤ D) (hscale : L^2*D ≤ (p-t)^2)
    (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hne : zeroExtendedTransportProfile n b F t x ≠ 0) :
    x ≤ (n-|b|)/2-L^2/2 := by
  have hs : 0 < p-t := sub_pos.mpr ht
  have hden : 0 < D+(p-t) := by linarith
  have he : L^2/2 ≤ (p-t)^2/(D+(p-t)) := by
    apply (le_div_iff₀ hden).2
    have hmul := mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hsD)
    nlinarith
  have hclear := zeroExtendedTransportProfile_clearance ht hD hband hne
  linarith

/-- A fixed lower remaining-time scale is valid throughout the walk,
including times when the actual remaining time is much larger than D. -/
theorem zeroExtendedTransportProfile_fixed_clearance {n b t x p q D E : ℝ}
    {F : ℝ → ℝ} (ht : t < p) (hD : |b| ≤ D) (hE : 0 < E)
    (hremain : E ≤ p-t) (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hne : zeroExtendedTransportProfile n b F t x ≠ 0) :
    x ≤ (n-|b|)/2-E^2/(D+E) := by
  have hs : 0 < p-t := sub_pos.mpr ht
  have hb := (zeroExtendedTransportProfile_support ht hband hne).2
  have hlo := inverseRemainingTime_lower (le_trans (abs_nonneg b) hD) hE
  have hmono := inverseRemainingTime_mono (d:=D) hE.le hremain
  have hanti := inverseRemainingTime_antitone_parameter (abs_nonneg b) hD hs.le
  linarith

/-- Uniform fixed-scale clearance without imposing remainingTime ≤ D. -/
theorem zeroExtendedTransportProfile_fixed_squared_margin {n b t x p q D E L : ℝ}
    {F : ℝ → ℝ} (ht : t < p) (hD : |b| ≤ D) (hDpos : 0 < D)
    (hE : 0 < E) (hremain : E ≤ p-t) (hED : E ≤ D)
    (hscale : L^2*D ≤ E^2) (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hne : zeroExtendedTransportProfile n b F t x ≠ 0) :
    x ≤ (n-|b|)/2-L^2/2 := by
  have hden : 0 < D+E := by linarith
  have he : L^2/2 ≤ E^2/(D+E) := by
    apply (le_div_iff₀ hden).2
    have hmul := mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hED)
    nlinarith
  have hclear := zeroExtendedTransportProfile_fixed_clearance ht hD hE hremain hband hne
  linarith

#print axioms inverseRemainingTime_le_self
#print axioms inverseRemainingTime_lower
#print axioms inverseRemainingTime_antitone_parameter
#print axioms zeroExtendedTransportProfile_clearance
#print axioms zeroExtendedTransportProfile_squared_margin
end
end AiMath.Quantum.Hamming

#print axioms AiMath.Quantum.Hamming.zeroExtendedTransportProfile_fixed_clearance
#print axioms AiMath.Quantum.Hamming.zeroExtendedTransportProfile_fixed_squared_margin
