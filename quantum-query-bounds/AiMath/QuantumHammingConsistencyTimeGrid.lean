module

public import AiMath.QuantumHammingConsistencyTimeTaylor
public import AiMath.QuantumHammingGridDerivativeSupport

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section
open scoped ContDiff

private theorem profile_time_envelope {n b t u x p q : ℝ} {G : ℝ → ℝ}
    (ht : t+2<p) (hpq : p≤q) (hu : t≤u ∧ u≤t+2)
    (hband : ∀ z, G z ≠ 0 → p≤z ∧ z≤q)
    (hne : zeroExtendedTransportProfile n b G u x ≠ 0) :
    (n-|b|)/2-inverseRemainingTime |b| (q-t)≤x ∧
      x≤(n-|b|)/2-inverseRemainingTime |b| (p-(t+2)) := by
  have htu : u<p := by linarith
  obtain ⟨hl,hh⟩ := zeroExtendedTransportProfile_support htu hband hne
  have hlow := inverseRemainingTime_mono (d:=|b|)
    (show 0≤q-u by linarith) (show q-u≤q-t by linarith)
  have hhigh := inverseRemainingTime_mono (d:=|b|)
    (show 0≤p-(t+2) by linarith) (show p-(t+2)≤p-u by linarith)
  constructor <;> linarith

/-- The actual time remainder is supported on the enclosing interval of
its two endpoint profiles and initial time jets. No support conclusion is
inferred from a continuous norm identity. -/
theorem timeSecondRemainder_support {n b t x p q : ℝ} {F : ℝ → ℝ}
    (ht : t+2<p) (hpq : p≤q) (hband : ∀ z, F z ≠ 0 → p≤z ∧ z≤q)
    (hne : timeSecondRemainder n b F t x ≠ 0) :
    (n-|b|)/2-inverseRemainingTime |b| (q-t)≤x ∧
      x≤(n-|b|)/2-inverseRemainingTime |b| (p-(t+2)) := by
  have hb1 : ∀ z, deriv F z ≠ 0 → p≤z ∧ z≤q := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_support_band hband 1
  have hb2 : ∀ z, deriv (deriv F) z ≠ 0 → p≤z ∧ z≤q := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using iteratedDeriv_support_band hband 2
  by_contra hout
  have hz0 : zeroExtendedTransportProfile n b F t x=0 := by
    by_contra hn
    exact hout (profile_time_envelope ht hpq ⟨le_rfl,by linarith⟩ hband hn)
  have hz2 : zeroExtendedTransportProfile n b F (t+2) x=0 := by
    by_contra hn
    exact hout (profile_time_envelope ht hpq ⟨by linarith,le_rfl⟩ hband hn)
  have hzd1 : zeroExtendedTransportProfile n b (deriv F) t x=0 := by
    by_contra hn
    exact hout (profile_time_envelope ht hpq ⟨le_rfl,by linarith⟩ hb1 hn)
  have hzd2 : zeroExtendedTransportProfile n b (deriv (deriv F)) t x=0 := by
    by_contra hn
    exact hout (profile_time_envelope ht hpq ⟨le_rfl,by linarith⟩ hb2 hn)
  apply hne
  simp [timeSecondRemainder,hz0,hz2,hzd1,hzd2]

/-- A finite-grid quantitative time-remainder estimate, for every shift
and grid size. Width and minimum speed are explicit geometric inputs; the
desired accumulated walk error is not an assumption. -/
theorem timeSecondRemainder_grid_bound {N : ℕ} {n b t p q sigma B M : ℝ}
    {F : ℝ → ℝ} (ht : t+2<p) (hpq : p≤q)
    (hband : ∀ z, F z ≠ 0 → p≤z ∧ z≤q)
    (hF : ContDiff ℝ ∞ F)
    (h3 : ∀ y, |iteratedDeriv 3 F y|≤M) (hB : 0<B)
    (hspeed : ∀ x,
      (n-|b|)/2-inverseRemainingTime |b| (q-t)≤x →
      x≤(n-|b|)/2-inverseRemainingTime |b| (p-(t+2)) → B≤beta n b x) :
    (∑ j : Fin N, (timeSecondRemainder n b F t ((j.val : ℝ)+sigma))^2)≤
      (inverseRemainingTime |b| (q-t)-inverseRemainingTime |b| (p-(t+2))+1)*
        (4*M/(3*Real.sqrt B))^2 := by
  have horder := inverseRemainingTime_mono (d:=|b|)
    (show 0≤p-(t+2) by linarith) (show p-(t+2)≤q-t by linarith)
  have hwidth : (n-|b|)/2-inverseRemainingTime |b| (q-t)≤
      (n-|b|)/2-inverseRemainingTime |b| (p-(t+2)) := by linarith
  have hM : 0≤M := (abs_nonneg _).trans (h3 0)
  have hSB := Real.sqrt_pos.2 hB
  have hpoint : ∀ x, |timeSecondRemainder n b F t x|≤4*M/(3*Real.sqrt B) := by
    intro x
    by_cases hz : timeSecondRemainder n b F t x=0
    · rw [hz,abs_zero]
      positivity
    · have hloc := timeSecondRemainder_support ht hpq hband hz
      have hBx := hspeed x hloc.1 hloc.2
      have hsqrt := Real.sqrt_le_sqrt hBx
      have hraw := timeSecondRemainder_abs_bound hF h3 (n:=n) (b:=b) (t:=t) (x:=x)
      apply hraw.trans
      exact div_le_div_of_nonneg_left (by positivity) (by positivity : 0<3*Real.sqrt B)
        (by linarith)
  have hh := shifted_grid_square_sum_le (N:=N) (σ:=sigma) hwidth
    (show 0≤4*M/(3*Real.sqrt B) by positivity)
    (fun x hx => timeSecondRemainder_support ht hpq hband hx) hpoint
  convert hh using 1 <;> ring

#print axioms timeSecondRemainder_support
#print axioms timeSecondRemainder_grid_bound

end
end AiMath.Quantum.Hamming
