module

public import AiMath.QuantumHammingPacketWidth
public import AiMath.QuantumHammingEndpointGeometry
public import AiMath.QuantumHammingSupportMargin

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

theorem packetWidth_le_bias_upper {L s D : ℝ} (hL : 1 ≤ L) (hs : L ≤ s)
    (hD : 4*s^2 ≤ D) : packetWidth L s D ≤ D := by
  have hs0 : 0 ≤ s := by linarith
  have hD0 : 0 ≤ D := by nlinarith
  have hr := Real.sq_sqrt hD0
  have hr0 := Real.sqrt_nonneg D
  have hsr : 2*s ≤ Real.sqrt D := by nlinarith
  have hLr : L ≤ Real.sqrt D/2 := by linarith
  have hsr' : s ≤ Real.sqrt D/2 := by linarith
  have hm := mul_le_mul hLr hsr' hs0 (by positivity : 0 ≤ Real.sqrt D/2)
  have hm' := mul_le_mul_of_nonneg_right hLr hr0
  dsimp only [packetWidth]
  nlinarith only [hm,hm',hr,hD0]

theorem packetWidth_squared_bias {L s D : ℝ} (hL : 0 ≤ L) (hs : 0 ≤ s) (hD : 0 ≤ D) :
    L^2*D ≤ (packetWidth L s D)^2 := by
  have hh := packetWidth_ge_biasScale hL hs (le_refl D)
  have hsquared := mul_self_le_mul_self (show 0 ≤ L*Real.sqrt D by positivity) hh
  nlinarith only [hsquared,Real.sq_sqrt hD]

theorem inverseRemainingTime_scale_margin {d D E L : ℝ}
    (hd : 0 ≤ d) (hdD : d ≤ D) (hD : 0 < D) (hE : 0 < E)
    (hED : E ≤ D) (hscale : L^2*D ≤ E^2) :
    L^2/2 ≤ inverseRemainingTime d E := by
  have hden : 0 < D+E := by linarith
  have hlower : L^2/2 ≤ E^2/(D+E) := by
    apply (le_div_iff₀ hden).2
    have hh := mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hED)
    nlinarith only [hh,hscale]
  exact hlower.trans ((inverseRemainingTime_lower (hd.trans hdD) hE).trans
    (inverseRemainingTime_antitone_parameter hd hdD hE.le))

theorem packetWidth_clearance {L s d D : ℝ}
    (hL : 1 ≤ L) (hs : L ≤ s) (hD : 4*s^2 ≤ D) (hd : 0 ≤ d) (hdD : d ≤ D) :
    L^2/2 ≤ inverseRemainingTime d (packetWidth L s D) := by
  have hs0 : 0 < s := by linarith
  have hD0 : 0 < D := by nlinarith
  exact inverseRemainingTime_scale_margin hd hdD hD0
    (packetWidth_pos (by linarith) hs0) (packetWidth_le_bias_upper hL hs hD)
    (packetWidth_squared_bias (by linarith) hs0.le hD0.le)

/-- Every time up to the concrete stopping time has a fixed physical
clearance. The bound is valid also when remaining time is much larger than D. -/
theorem actualPacket_fixed_margin {n b ell D L T t x : ℝ}
    (F : ℝ → ℝ) (hell : 0 < ell) (hwall : 3*ell ≤ (n-|b|)/2)
    (hD : |b| ≤ D) (hDpos : 0 < D) (hED : ell ≤ D) (hscale : L^2*D ≤ ell^2)
    (hstop : ell ≤ initialRemaining n |b| (2*ell)-T)
    (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hband : ∀ z, F z ≠ 0 → initialRemaining n |b| (2*ell) ≤ z ∧
      z ≤ initialRemaining n |b| ell)
    (hne : zeroExtendedTransportProfile n b F t x ≠ 0) :
    ell ≤ x ∧ x ≤ (n-|b|)/2-L^2/2 := by
  have ht : t < initialRemaining n |b| (2*ell) := by linarith
  have hremain : ell ≤ initialRemaining n |b| (2*ell)-t := by linarith
  have hu := zeroExtendedTransportProfile_fixed_squared_margin ht hD hDpos hell hremain hED hscale hband hne
  have hsupport := zeroExtendedTransportProfile_support ht hband hne
  have hpq : initialRemaining n |b| (2*ell) ≤ initialRemaining n |b| ell := by
    exact remainingTime_mono (abs_nonneg b) (by linarith : 0 ≤ (n-|b|)/2-2*ell)
      (by linarith)
  have hq : 0 ≤ initialRemaining n |b| ell-t := by linarith
  have hinv := inverseRemainingTime_mono (d:=|b|) hq
    (show initialRemaining n |b| ell-t ≤ initialRemaining n |b| ell by linarith)
  have he : inverseRemainingTime |b| (initialRemaining n |b| ell)=(n-|b|)/2-ell :=
    inverseRemainingTime_remaining (abs_nonneg b) (by linarith)
  rw [he] at hinv
  constructor
  · linarith [hsupport.1]
  · exact hu

#print axioms packetWidth_clearance
#print axioms actualPacket_fixed_margin
end
end AiMath.Quantum.Hamming
