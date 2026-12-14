module

public import AiMath.QuantumHammingTransportSupport
public import AiMath.QuantumHammingConsistencySmooth

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section
open scoped ContDiff

theorem continuous_remainingTime (d : ℝ) : Continuous (remainingTime d) := by
  exact Real.continuous_sqrt.comp (continuous_id.mul (continuous_id.add continuous_const))

theorem contDiffAt_transportProfile {n b t x : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x) (hF : ContDiff ℝ ∞ F) :
    ContDiffAt ℝ ∞ (transportProfile n b F t) x := by
  let w := (n-|b|)/2
  have hq : 0 < w-x := by dsimp [w]; linarith
  have hprod : 0 < (w-x)*(w-x+|b|) :=
    mul_pos hq (by linarith [abs_nonneg b])
  have hc : ContDiffAt ℝ ∞ (fun y : ℝ => w-y) x :=
    contDiffAt_const.sub contDiffAt_id
  have habs : ContDiffAt ℝ ∞ (fun _ : ℝ => |b|) x := contDiffAt_const
  have ht : ContDiffAt ℝ ∞ (fun _ : ℝ => t) x := contDiffAt_const
  have hg := (hc.mul (hc.add habs)).sqrt hprod.ne'
  have hnum := hF.contDiffAt.comp x (hg.add ht)
  have hr : 0 < n-2*x := lt_of_le_of_lt (abs_nonneg b) hb
  have hp := beta_pos hr hb
  have hBeta : ContDiffAt ℝ ∞ (beta n b) x := (contDiffAt_beta hr hb).of_le le_top
  have hden := hBeta.sqrt hp.ne'
  exact hnum.div hden (Real.sqrt_pos.2 hp).ne'

/-- The gap below the initial support gives an actual zero neighbourhood,
including at the physical wall where the raw expression may be singular. -/
theorem zeroExtendedTransportProfile_eventuallyZero {n b t x p q : ℝ} {F : ℝ → ℝ}
    (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (harg : remainingTime |b| ((n-|b|)/2-x)+t < p) :
    Filter.EventuallyEq (nhds x) (zeroExtendedTransportProfile n b F t)
      (fun _ => 0) := by
  have hc : Continuous (fun y : ℝ => remainingTime |b| ((n-|b|)/2-y)+t) :=
    ((continuous_remainingTime |b|).comp (continuous_const.sub continuous_id)).add continuous_const
  have hopen := isOpen_lt hc (continuous_const : Continuous (fun _ : ℝ => p))
  filter_upwards [hopen.mem_nhds harg] with y hy
  have hz : F (remainingTime |b| ((n-|b|)/2-y)+t)=0 := by
    by_contra hn
    have hb := (hband _ hn).1
    linarith
  simp [zeroExtendedTransportProfile,transportProfile,hz]

/-- A smooth initial profile supported above the elapsed time gives a
smooth physical zero extension. No differentiability at a nonzero wall
value is asserted. -/
theorem contDiffAt_zeroExtendedTransportProfile {n b t x p q : ℝ} {F : ℝ → ℝ}
    (ht : t < p) (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hF : ContDiff ℝ ∞ F) :
    ContDiffAt ℝ ∞ (zeroExtendedTransportProfile n b F t) x := by
  let w := (n-|b|)/2
  by_cases hx : x < w
  · have hb : |b| < n-2*x := by dsimp [w] at hx; linarith
    exact (contDiffAt_transportProfile hb hF).congr_of_eventuallyEq
      (zeroExtendedTransportProfile_eventuallyEq hb)
  · by_cases he : x=w
    · have harg : remainingTime |b| ((n-|b|)/2-x)+t < p := by
        rw [he]
        simpa [w,remainingTime] using ht
      exact contDiffAt_const.congr_of_eventuallyEq
        (zeroExtendedTransportProfile_eventuallyZero hband harg)
    · have hgt : w < x := by
        apply lt_of_not_ge
        intro hle
        exact he (le_antisymm hle (le_of_not_gt hx))
      have hz : Filter.EventuallyEq (nhds x) (zeroExtendedTransportProfile n b F t)
          (fun _ => 0) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
        simp [zeroExtendedTransportProfile,show ¬y<(n-|b|)/2 from not_lt.mpr hy.le]
      exact contDiffAt_const.congr_of_eventuallyEq hz

#print axioms contDiffAt_transportProfile
#print axioms zeroExtendedTransportProfile_eventuallyZero
#print axioms contDiffAt_zeroExtendedTransportProfile
end
end AiMath.Quantum.Hamming
