module

public import AiMath.QuantumHammingConsistencyTaylor
public import AiMath.QuantumHammingTransportSmooth
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped ContDiff
noncomputable section

theorem zeroExtendedTransportProfile_time_deriv (n b t x : ℝ) (F : ℝ → ℝ) :
    deriv (fun s => zeroExtendedTransportProfile n b F s x) t=
      zeroExtendedTransportProfile n b (deriv F) t x := by
  by_cases hx : x<(n-|b|)/2
  · have he : (fun s => zeroExtendedTransportProfile n b F s x)=
        (fun s => F (remainingTime |b| ((n-|b|)/2-x)+s)/Real.sqrt (beta n b x)) := by
      ext s
      simp [zeroExtendedTransportProfile,transportProfile,hx]
    rw [he,deriv_div_const,deriv_comp_const_add]
    simp [zeroExtendedTransportProfile,transportProfile,hx]
  · have he : (fun s => zeroExtendedTransportProfile n b F s x)=(fun _ => 0) := by
      ext s
      simp [zeroExtendedTransportProfile,hx]
    rw [he]
    simp [zeroExtendedTransportProfile,hx]

theorem zeroExtendedTransportProfile_time_deriv_two (n b t x : ℝ) (F : ℝ → ℝ) :
    deriv (deriv (fun s => zeroExtendedTransportProfile n b F s x)) t=
      zeroExtendedTransportProfile n b (deriv (deriv F)) t x := by
  have he : deriv (fun s => zeroExtendedTransportProfile n b F s x)=
      (fun s => zeroExtendedTransportProfile n b (deriv F) s x) := by
    ext s
    exact zeroExtendedTransportProfile_time_deriv n b s x F
  rw [he,zeroExtendedTransportProfile_time_deriv]

/-- Actual second-order time residual, written using the exactly identified
time-derivative profiles. No PDE differentiation or L³ identity is needed. -/
def timeSecondRemainder (n b : ℝ) (F : ℝ → ℝ) (t x : ℝ) : ℝ :=
  zeroExtendedTransportProfile n b F (t+2) x-zeroExtendedTransportProfile n b F t x-
    2*zeroExtendedTransportProfile n b (deriv F) t x-
    2*zeroExtendedTransportProfile n b (deriv (deriv F)) t x

theorem timeSecondRemainder_actual (n b t x : ℝ) (F : ℝ → ℝ) :
    timeSecondRemainder n b F t x=
      zeroExtendedTransportProfile n b F (t+2) x-zeroExtendedTransportProfile n b F t x-
        2*deriv (fun s => zeroExtendedTransportProfile n b F s x) t-
        2*deriv (deriv (fun s => zeroExtendedTransportProfile n b F s x)) t := by
  rw [zeroExtendedTransportProfile_time_deriv,zeroExtendedTransportProfile_time_deriv_two]
  rfl

theorem timeSecondRemainder_left {n b t x : ℝ} (F : ℝ → ℝ) (hx : x<(n-|b|)/2) :
    timeSecondRemainder n b F t x=
      scalarSecondRemainder F (remainingTime |b| ((n-|b|)/2-x)+t) 2/
        Real.sqrt (beta n b x) := by
  have he : remainingTime |b| ((n-|b|)/2-x)+(t+2)=
      (remainingTime |b| ((n-|b|)/2-x)+t)+2 := by ring
  dsimp [timeSecondRemainder,scalarSecondRemainder]
  simp only [zeroExtendedTransportProfile,hx,ite_true,transportProfile,he]
  ring

/-- A genuine global pointwise time-remainder bound for the physical zero
extension, by Taylor expansion of F itself. The sole quantitative input is
an actual global third derivative bound on F. Grid counting/width estimates
and the initial ell-dependent bound on F''' remain separate obligations. -/
theorem timeSecondRemainder_abs_bound {n b t x M : ℝ} {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (h3 : ∀ y, |iteratedDeriv 3 F y|≤M) :
    |timeSecondRemainder n b F t x|≤4*M/(3*Real.sqrt (beta n b x)) := by
  have hM : 0≤M := (abs_nonneg _).trans (h3 0)
  by_cases hx : x<(n-|b|)/2
  · have hb : |b|<n-2*x := by linarith
    have hr : 0<n-2*x := (abs_nonneg b).trans_lt hb
    have hS := Real.sqrt_pos.2 (beta_pos hr hb)
    let theta := remainingTime |b| ((n-|b|)/2-x)+t
    have hF3 : ContDiff ℝ 3 F := hF.of_le (by simp)
    have hF2 : ContDiffAt ℝ 2 F theta := hF.contDiffAt.of_le (by simp)
    have he := scalarSecondRemainder_bound (s:=2) (by norm_num) hF3.contDiffOn hF2 (fun y _ => h3 y)
    have hscalar : |scalarSecondRemainder F theta 2|≤(4/3:ℝ)*M := by
      calc
        _ ≤ M*|(2:ℝ)|^3/6 := he
        _ = _ := by norm_num; ring
    rw [timeSecondRemainder_left F hx,abs_div,abs_of_pos hS]
    calc
      _ ≤ ((4/3:ℝ)*M)/Real.sqrt (beta n b x) :=
        div_le_div_of_nonneg_right hscalar hS.le
      _ = _ := by field_simp [hS.ne'] <;> ring
  · have hz : timeSecondRemainder n b F t x=0 := by
      simp [timeSecondRemainder,zeroExtendedTransportProfile,hx]
    rw [hz,abs_zero]
    exact div_nonneg (by positivity) (by positivity)

#print axioms zeroExtendedTransportProfile_time_deriv_two
#print axioms timeSecondRemainder_actual
#print axioms timeSecondRemainder_abs_bound

end
end AiMath.Quantum.Hamming
