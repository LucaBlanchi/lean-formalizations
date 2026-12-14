module

public import AiMath.QuantumHammingTimeGeometry
public import AiMath.QuantumHammingInitialSupport
public import AiMath.QuantumHammingConsistencyGap

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

/-- Coarse scaling of the literal remaining-time coordinate, including
zero bias. It does not divide by d. -/
theorem remainingTime_scale_two {d a b : ℝ} (hd : 0 ≤ d)
    (ha : 0 < a) (hb : 0 < b) (hab : b ≤ 2*a) :
    remainingTime d b ≤ 2*remainingTime d a := by
  have hAsq : (remainingTime d a)^2=a*(a+d) := Real.sq_sqrt (by positivity)
  have hBsq : (remainingTime d b)^2=b*(b+d) := Real.sq_sqrt (by positivity)
  have habsq := (sq_le_sq₀ hb.le (show 0 ≤ 2*a by positivity)).2 hab
  have hprod := mul_le_mul_of_nonneg_left hab hd
  have hA := remainingTime_nonneg d a
  have hB := remainingTime_nonneg d b
  nlinarith [mul_nonneg hd ha.le]

theorem beta_eq_remainingSpeed {n b x : ℝ} (hb : |b| < n-2*x) :
    beta n b x=remainingSpeed |b| (remainingTime |b| (interiorGap n b x)) := by
  have hD := interiorGap_pos hb
  have hs : 0 < remainingTime |b| (interiorGap n b x) := by
    apply Real.sqrt_pos.2
    exact mul_pos hD (by linarith [abs_nonneg b])
  have h := beta_inverseRemainingTime (n:=n) (b:=b) hs
  rw [inverseRemainingTime_remaining (abs_nonneg b) hD.le] at h
  have hx : (n-|b|)/2-interiorGap n b x=x := by dsimp [interiorGap]; ring
  rw [hx] at h
  exact h

/-- Doubling the physical clearance changes the actual speed by at most
factor two. Both points must belong to the true physical interior. -/
theorem beta_gap_ratio {n b x y : ℝ} (hx : |b| < n-2*x) (hy : |b| < n-2*y)
    (hgap : interiorGap n b x ≤ 2*interiorGap n b y) :
    beta n b x ≤ 2*beta n b y := by
  have hDx := interiorGap_pos hx
  have hDy := interiorGap_pos hy
  have hry : 0 < n-2*y := (abs_nonneg b).trans_lt hy
  have hBy := beta_pos hry hy
  by_cases hsmall : interiorGap n b x ≤ interiorGap n b y
  · have hxy : y ≤ x := by dsimp [interiorGap] at hsmall; linarith
    have hb := beta_antitone_interior hxy hx
    linarith
  · have horder : interiorGap n b y ≤ interiorGap n b x := le_of_lt (lt_of_not_ge hsmall)
    have hSorder := remainingTime_mono (abs_nonneg b) hDy.le horder
    have hSratio := remainingTime_scale_two (abs_nonneg b) hDy hDx hgap
    have hSy : 0 < remainingTime |b| (interiorGap n b y) := by
      apply Real.sqrt_pos.2
      exact mul_pos hDy (by linarith [abs_nonneg b])
    have hratio : remainingTime |b| (interiorGap n b x)/
        remainingTime |b| (interiorGap n b y) ≤ 2 :=
      (div_le_iff₀ hSy).2 hSratio
    have hs := remainingSpeed_ratio (d:=|b|) hSy hSorder
    rw [beta_eq_remainingSpeed hx,beta_eq_remainingSpeed hy]
    exact hs.trans (mul_le_mul_of_nonneg_right hratio (remainingSpeed_pos hSy).le)

/-- Actual coefficient comparability on the full Taylor neighbourhood.
The margin is an explicit clearance condition, not a local-error estimate. -/
theorem neighbour_clearance_speed {n b x y rho : ℝ}
    (hb : |b| < n-2*x) (hrho : 0 ≤ rho) (hnear : |y-x| ≤ rho)
    (hmargin : 2*rho ≤ interiorGap n b x) :
    |b| < n-2*y ∧
      interiorGap n b x/2 ≤ interiorGap n b y ∧
      interiorGap n b y ≤ 2*interiorGap n b x ∧
      beta n b x/2 ≤ beta n b y ∧ beta n b y ≤ 2*beta n b x := by
  have hD := interiorGap_pos hb
  obtain ⟨hl,hu⟩ := abs_le.mp hnear
  have hdelta : interiorGap n b y=interiorGap n b x-(y-x) := by
    dsimp [interiorGap]
    ring
  have hDy : 0 < interiorGap n b y := by linarith
  have hby : |b| < n-2*y := by dsimp [interiorGap] at hDy; linarith
  have hlow : interiorGap n b x/2 ≤ interiorGap n b y := by linarith
  have hhigh : interiorGap n b y ≤ 2*interiorGap n b x := by linarith
  have hsx := beta_gap_ratio hb hby (by linarith)
  have hsy := beta_gap_ratio hby hb hhigh
  exact ⟨hby,hlow,hhigh,by linarith,hsy⟩

#print axioms remainingTime_scale_two
#print axioms beta_eq_remainingSpeed
#print axioms beta_gap_ratio
#print axioms neighbour_clearance_speed
end
end AiMath.Quantum.Hamming
