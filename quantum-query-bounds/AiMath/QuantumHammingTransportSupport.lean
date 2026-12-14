module

public import AiMath.QuantumHammingTransportProfile

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

/-- The physical-domain profile, extended by zero above the minority wall.
The unrestricted analytic expression alone can have a reflected branch on
the opposite side of its pole and is not the global packet. -/
def zeroExtendedTransportProfile (n b : ℝ) (F : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if x < (n-|b|)/2 then transportProfile n b F t x else 0

theorem inverseRemainingTime_mono {d s v : ℝ} (hs : 0 ≤ s) (hsv : s ≤ v) :
    inverseRemainingTime d s ≤ inverseRemainingTime d v := by
  have hsq : d^2+4*s^2 ≤ d^2+4*v^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hsv) (show 0 ≤ v+s by linarith)
    nlinarith
  have hroot := Real.sqrt_le_sqrt hsq
  unfold inverseRemainingTime
  linarith

/-- Exact support propagation for the actual zero-extended packet. -/
theorem zeroExtendedTransportProfile_support {n b t x p q : ℝ} {F : ℝ → ℝ}
    (ht : t < p) (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hne : zeroExtendedTransportProfile n b F t x ≠ 0) :
    (n-|b|)/2-inverseRemainingTime |b| (q-t) ≤ x ∧
      x ≤ (n-|b|)/2-inverseRemainingTime |b| (p-t) := by
  let w := (n-|b|)/2
  have hx : x < w := by
    by_contra hh
    apply hne
    simp only [zeroExtendedTransportProfile,show ¬x<(n-|b|)/2 from hh,ite_false]
  have hδ : 0 < w-x := sub_pos.mpr hx
  have hF : F (remainingTime |b| (w-x)+t) ≠ 0 := by
    intro hz
    dsimp [w] at hz
    apply hne
    simp only [zeroExtendedTransportProfile,show x<(n-|b|)/2 from hx,ite_true,
      transportProfile,hz,zero_div]
  obtain ⟨hl,hu⟩ := hband _ hF
  have hlo := inverseRemainingTime_mono (d:=|b|)
    (show 0 ≤ p-t by linarith) (show p-t ≤ remainingTime |b| (w-x) by linarith)
  have hhi := inverseRemainingTime_mono (d:=|b|)
    (remainingTime_nonneg |b| (w-x)) (show remainingTime |b| (w-x) ≤ q-t by linarith)
  rw [inverseRemainingTime_remaining (abs_nonneg b) hδ.le] at hlo hhi
  change w-inverseRemainingTime |b| (q-t) ≤ x ∧ x ≤ w-inverseRemainingTime |b| (p-t)
  constructor <;> linarith

/-- Local calculus on the strict physical interior is unchanged by the
zero extension. This does not claim regularity at the wall. -/
theorem zeroExtendedTransportProfile_eventuallyEq {n b t x : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x) :
    Filter.EventuallyEq (nhds x) (zeroExtendedTransportProfile n b F t)
      (transportProfile n b F t) := by
  have hx : x < (n-|b|)/2 := by linarith
  filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
  change y<(n-|b|)/2 at hy
  simp only [zeroExtendedTransportProfile,hy,ite_true]

#print axioms inverseRemainingTime_mono
#print axioms zeroExtendedTransportProfile_support
#print axioms zeroExtendedTransportProfile_eventuallyEq
end
end AiMath.Quantum.Hamming
