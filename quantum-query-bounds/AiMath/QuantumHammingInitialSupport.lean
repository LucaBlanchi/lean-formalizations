module

public import AiMath.QuantumHammingInitialProfile
public import AiMath.QuantumHammingTransportSupport

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

theorem remainingTime_mono {d u v : ℝ} (hd : 0≤d) (hu : 0≤u) (huv : u≤v) :
    remainingTime d u≤remainingTime d v := by
  apply Real.sqrt_le_sqrt
  exact mul_le_mul huv (by linarith : u+d≤v+d) (by positivity) (by linarith)

theorem initialProfile_band {n b lower upper y : ℝ} {f : ℝ → ℝ}
    (hgap : upper<(n-|b|)/2)
    (hband : ∀ x, f x≠0 → lower≤x ∧ x≤upper)
    (hne : initialProfile n b f y≠0) :
    remainingTime |b| ((n-|b|)/2-upper)≤y ∧
      y≤remainingTime |b| ((n-|b|)/2-lower) := by
  have hy : 0<y := by
    by_contra hh
    exact hne (by simp [initialProfile,hh])
  have hf : f (initialCoordinate n b y)≠0 := by
    intro hz
    apply hne
    simp [initialProfile,hy,hz]
  obtain ⟨hl,hu⟩ := hband _ hf
  have hinv := inverseRemainingTime_nonneg (s:=y) (abs_nonneg b)
  have hlo : (n-|b|)/2-upper ≤ inverseRemainingTime |b| y := by
    dsimp [initialCoordinate] at hu
    linarith
  have hhi : inverseRemainingTime |b| y≤(n-|b|)/2-lower := by
    dsimp [initialCoordinate] at hl
    linarith
  have hleft := remainingTime_mono (abs_nonneg b) (by linarith : 0≤(n-|b|)/2-upper) hlo
  have hright := remainingTime_mono (abs_nonneg b) hinv hhi
  rw [remainingTime_inverse hy.le] at hleft hright
  exact ⟨hleft,hright⟩

/-- At time zero the actual coordinate-transferred profile recovers the
original packet, exactly, at every physical site. -/
theorem initialProfile_transport_zero {n b x : ℝ} {f : ℝ → ℝ}
    (hx : x<(n-|b|)/2) :
    transportProfile n b (initialProfile n b f) 0 x=f x := by
  have hq : 0<(n-|b|)/2-x := sub_pos.mpr hx
  have harg : 0<remainingTime |b| ((n-|b|)/2-x) := by
    apply Real.sqrt_pos.2
    exact mul_pos hq (by linarith [abs_nonneg b])
  have hi : initialCoordinate n b (remainingTime |b| ((n-|b|)/2-x))=x := by
    unfold initialCoordinate
    rw [inverseRemainingTime_remaining (abs_nonneg b) hq.le]
    ring
  have hb : |b|<n-2*x := by linarith
  have hr : 0<n-2*x := (abs_nonneg b).trans_lt hb
  have hp := Real.sqrt_pos.2 (beta_pos hr hb)
  simp only [transportProfile,add_zero,initialProfile,if_pos harg,hi]
  exact mul_div_cancel_left₀ (f x) hp.ne'

#print axioms initialProfile_band
#print axioms initialProfile_transport_zero
end
end AiMath.Quantum.Hamming
