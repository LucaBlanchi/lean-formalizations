module

public import AiMath.QuantumHammingErrorPotential
public import AiMath.QuantumHammingTimeGeometry

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
noncomputable section

theorem uniformErrorEnvelope_antitone {ell d : ℝ} (hell : 0<ell) (hd : 0≤d) :
    AntitoneOn (uniformErrorEnvelope ell d) (Set.Ioi 0) := by
  intro a ha b hb hab
  change 0<a at ha
  change 0<b at hb
  unfold uniformErrorEnvelope
  have hC : 0≤d*Real.sqrt d/ell^3+Real.sqrt d/ell := by positivity
  have hden : 0<a*Real.sqrt a := by positivity
  have hden' : a*Real.sqrt a≤b*Real.sqrt b := by gcongr
  have h1 := div_le_div_of_nonneg_left hC hden hden'
  have h2 := div_le_div_of_nonneg_left (show (0:ℝ)≤1 by norm_num)
    (show 0<ell*a by positivity) (show ell*a≤ell*b by gcongr)
  have h3 := div_le_div_of_nonneg_left (show (0:ℝ)≤1 by norm_num)
    (show 0<a^2 by positivity) (show a^2≤b^2 by gcongr)
  linarith

theorem uniformErrorPotential_increment_lower {ell d a b : ℝ}
    (hell : 0<ell) (hd : 0≤d) (ha : 0<a) (hab : a≤b) :
    (b-a)*uniformErrorEnvelope ell d b ≤
      uniformErrorPotential ell d b-uniformErrorPotential ell d a := by
  have hi : IntervalIntegrable (uniformErrorEnvelope ell d)
      MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact (continuousAt_uniformErrorEnvelope hell (ha.trans_le hx.1)).continuousWithinAt
  have hh := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ => uniformErrorEnvelope ell d b) MeasureTheory.volume a b) hi
    (fun x hx => uniformErrorEnvelope_antitone hell hd
      (ha.trans_le hx.1) (ha.trans_le hab) hx.2)
  rw [integral_uniformErrorEnvelope hell ha hab] at hh
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using hh

/-- A one-step estimate preserves the speed factor, which is essential:
the time variable is not the radial clearance variable. -/
theorem weightedError_step {ell d s : ℝ} (hell : 0<ell) (hd : 0≤d) (hs : 2≤s) :
    remainingSpeed d s * uniformErrorEnvelope ell d (inverseRemainingTime d s) ≤
      2*(uniformErrorPotential ell d (inverseRemainingTime d s) -
        uniformErrorPotential ell d (inverseRemainingTime d (s-1))) := by
  have ha : 0<s-1 := by linarith
  have hab : s-1≤s := by linarith
  have hwidth := inverseRemainingTime_width_lower (d:=d) ha hab
  have hratio := remainingSpeed_ratio (d:=d) ha hab
  have hspeed := remainingSpeed_pos (d:=d) ha
  have hquot : s/(s-1)≤2 := (div_le_iff₀ ha).2 (by linarith)
  have htwospeed : remainingSpeed d s≤2*remainingSpeed d (s-1) :=
    hratio.trans (mul_le_mul_of_nonneg_right hquot hspeed.le)
  have hδa := inverseRemainingTime_pos hd ha
  have hδab := inverseRemainingTime_mono (d:=d) ha.le hab
  have hinc := uniformErrorPotential_increment_lower hell hd hδa hδab
  have hH := (uniformErrorEnvelope_pos hell hd
    (inverseRemainingTime_pos hd (by linarith : 0<s))).le
  have hW : remainingSpeed d s≤
      2*(inverseRemainingTime d s-inverseRemainingTime d (s-1)) := by
    nlinarith only [hwidth,htwospeed]
  nlinarith only [hinc,mul_le_mul_of_nonneg_right hW hH]

/-- Exact telescoping across every time step. No time integral is silently
replaced by a clearance integral: the preceding lemma accounts for speed. -/
theorem weightedError_sum {ell d s : ℝ} (T : ℕ)
    (hell : 0<ell) (hd : 0≤d) (hstop : 2≤s-(T:ℝ)) :
    (∑ j ∈ Finset.range T, remainingSpeed d (s-(j:ℝ)) *
      uniformErrorEnvelope ell d (inverseRemainingTime d (s-(j:ℝ)))) ≤
      2*(uniformErrorPotential ell d (inverseRemainingTime d s) -
        uniformErrorPotential ell d (inverseRemainingTime d (s-(T:ℝ)))) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hsT : 2≤s-(T:ℝ) := by
      push_cast at hstop
      linarith
    have hi := ih hsT
    have hstep := weightedError_step (ell:=ell) (d:=d) hell hd hsT
    rw [Finset.sum_range_succ]
    have he : s-(T:ℝ)-1=s-((T+1:ℕ):ℝ) := by push_cast; ring
    rw [he] at hstep
    linarith

#print axioms uniformErrorEnvelope_antitone
#print axioms weightedError_step
#print axioms weightedError_sum
end
end AiMath.Quantum.Hamming
