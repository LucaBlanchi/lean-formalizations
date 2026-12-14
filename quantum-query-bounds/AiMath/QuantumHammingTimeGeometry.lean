module

public import AiMath.QuantumHammingConsistencyTimeGrid
public import AiMath.QuantumHammingCharacteristicODE

@[expose] public section

set_option maxHeartbeats 800000
namespace AiMath.Quantum.Hamming
noncomputable section
open scoped ContDiff BigOperators

/-- The actual radial speed in the positive remaining-time coordinate. -/
def remainingSpeed (d s : ℝ) : ℝ := 2*s/Real.sqrt (d^2+4*s^2)

theorem remainingSpeed_pos {d s : ℝ} (hs : 0 < s) : 0 < remainingSpeed d s := by
  unfold remainingSpeed
  positivity

theorem remainingSpeed_mono {d a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    remainingSpeed d a ≤ remainingSpeed d b := by
  have hb : 0 < b := ha.trans_le hab
  have hA := Real.sqrt_pos.2 (by positivity : 0 < d^2+4*a^2)
  have hB := Real.sqrt_pos.2 (by positivity : 0 < d^2+4*b^2)
  have hAsq := Real.sq_sqrt (by positivity : 0 ≤ d^2+4*a^2)
  have hBsq := Real.sq_sqrt (by positivity : 0 ≤ d^2+4*b^2)
  have habsq := (sq_le_sq₀ ha.le hb.le).2 hab
  have hprod := mul_le_mul_of_nonneg_left habsq (sq_nonneg d)
  have hsq : (a*Real.sqrt (d^2+4*b^2))^2 ≤
      (b*Real.sqrt (d^2+4*a^2))^2 := by
    rw [mul_pow,mul_pow,hAsq,hBsq]
    nlinarith only [hprod]
  have hcross := (sq_le_sq₀ (by positivity : 0 ≤ a*Real.sqrt (d^2+4*b^2))
    (by positivity : 0 ≤ b*Real.sqrt (d^2+4*a^2))).1 hsq
  apply (div_le_div_iff₀ hA hB).2
  linarith

theorem remainingSpeed_ratio {d a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    remainingSpeed d b ≤ (b/a)*remainingSpeed d a := by
  have hb : 0 < b := ha.trans_le hab
  have hA := Real.sqrt_pos.2 (by positivity : 0 < d^2+4*a^2)
  have hroots : Real.sqrt (d^2+4*a^2) ≤ Real.sqrt (d^2+4*b^2) := by
    apply Real.sqrt_le_sqrt
    nlinarith [(sq_le_sq₀ ha.le hb.le).2 hab]
  calc
    _ ≤ 2*b/Real.sqrt (d^2+4*a^2) :=
      div_le_div_of_nonneg_left (by positivity) hA hroots
    _ = _ := by unfold remainingSpeed; field_simp [ha.ne'] <;> ring

/-- Convexity of the inverse characteristic, proved directly from the
explicit radical formula rather than postulated as a transport estimate. -/
theorem inverseRemainingTime_width {d a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    inverseRemainingTime d b-inverseRemainingTime d a ≤
      (b-a)*remainingSpeed d b := by
  have hb : 0 < b := ha.trans_le hab
  have hA := Real.sqrt_pos.2 (by positivity : 0 < d^2+4*a^2)
  have hB := Real.sqrt_pos.2 (by positivity : 0 < d^2+4*b^2)
  have hAsq := Real.sq_sqrt (by positivity : 0 ≤ d^2+4*a^2)
  have hBsq := Real.sq_sqrt (by positivity : 0 ≤ d^2+4*b^2)
  have hmono := remainingSpeed_mono (d:=d) ha hab
  have hcross := (div_le_div_iff₀ hA hB).1 hmono
  have hfrac : (b+a)/(Real.sqrt (d^2+4*b^2)+Real.sqrt (d^2+4*a^2)) ≤
      b/Real.sqrt (d^2+4*b^2) := by
    apply (div_le_div_iff₀ (add_pos hB hA) hB).2
    linarith
  calc
    _ = 2*(b-a)*((b+a)/(Real.sqrt (d^2+4*b^2)+Real.sqrt (d^2+4*a^2))) := by
      unfold inverseRemainingTime
      field_simp [(add_pos hB hA).ne']
      linear_combination hBsq-hAsq
    _ ≤ 2*(b-a)*(b/Real.sqrt (d^2+4*b^2)) :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = _ := by unfold remainingSpeed; ring

theorem inverseRemainingTime_width_lower {d a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b-a)*remainingSpeed d a ≤ inverseRemainingTime d b-inverseRemainingTime d a := by
  have hb : 0 < b := ha.trans_le hab
  have hA := Real.sqrt_pos.2 (by positivity : 0 < d^2+4*a^2)
  have hB := Real.sqrt_pos.2 (by positivity : 0 < d^2+4*b^2)
  have hAsq := Real.sq_sqrt (by positivity : 0 ≤ d^2+4*a^2)
  have hBsq := Real.sq_sqrt (by positivity : 0 ≤ d^2+4*b^2)
  have hmono := remainingSpeed_mono (d:=d) ha hab
  have hcross := (div_le_div_iff₀ hA hB).1 hmono
  have hfrac : a/Real.sqrt (d^2+4*a^2) ≤
      (b+a)/(Real.sqrt (d^2+4*b^2)+Real.sqrt (d^2+4*a^2)) := by
    apply (div_le_div_iff₀ hA (add_pos hB hA)).2
    linarith
  calc
    _ = 2*(b-a)*(a/Real.sqrt (d^2+4*a^2)) := by unfold remainingSpeed; ring
    _ ≤ 2*(b-a)*((b+a)/(Real.sqrt (d^2+4*b^2)+Real.sqrt (d^2+4*a^2))) :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = _ := by
      unfold inverseRemainingTime
      field_simp [(add_pos hB hA).ne']
      simp only [mul_comm] at *
      linear_combination hAsq-hBsq

theorem inverse_remainingSpeed_le {d a : ℝ} (hd : 0 ≤ d) (ha : 0 < a) :
    1/remainingSpeed d a ≤ 1+d/(2*a) := by
  have hroot := Real.sqrt_nonneg (d^2+4*a^2)
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ d^2+4*a^2)
  have hupper : Real.sqrt (d^2+4*a^2) ≤ d+2*a := by
    nlinarith [mul_nonneg hd ha.le]
  calc
    _ = Real.sqrt (d^2+4*a^2)/(2*a) := by unfold remainingSpeed; field_simp
    _ ≤ (d+2*a)/(2*a) := div_le_div_of_nonneg_right hupper (by positivity)
    _ = _ := by field_simp [ha.ne'] <;> ring

/-- The width divided by minimum speed has the correct packet scale.
All inputs concern actual interval endpoints and elementary scale choices. -/
theorem inverse_width_speed_scale {d a b ell K : ℝ}
    (hell : 2 ≤ ell) (ha : ell ≤ a) (hab : a ≤ b)
    (hwidth : b-a ≤ K*ell) (hd : 0 ≤ d) (hdell : d ≤ ell^2) :
    (inverseRemainingTime d b-inverseRemainingTime d a+1)/remainingSpeed d a ≤
      (K*(K+1)+1)*ell := by
  have hellpos : 0 < ell := by linarith
  have hapos : 0 < a := hellpos.trans_le ha
  have hspeed := remainingSpeed_pos (d:=d) hapos
  have hK : 0 ≤ K := by nlinarith
  have hratio : b/a ≤ K+1 := by
    apply (div_le_iff₀ hapos).2
    have hk := mul_le_mul_of_nonneg_left ha hK
    nlinarith
  have hspeedratio : remainingSpeed d b ≤ (K+1)*remainingSpeed d a :=
    (remainingSpeed_ratio hapos hab).trans (mul_le_mul_of_nonneg_right hratio hspeed.le)
  have hΔ := inverseRemainingTime_width (d:=d) hapos hab
  have hscaled : (inverseRemainingTime d b-inverseRemainingTime d a)/remainingSpeed d a ≤
      K*(K+1)*ell := by
    apply (div_le_iff₀ hspeed).2
    have hprod := mul_le_mul_of_nonneg_left hspeedratio (sub_nonneg.mpr hab)
    have hprod2 := mul_le_mul_of_nonneg_right hwidth
      (mul_nonneg (by positivity : 0 ≤ K+1) hspeed.le)
    nlinarith
  have hi := inverse_remainingSpeed_le hd hapos
  have hsmall : d/(2*a) ≤ ell/2 := by
    apply (div_le_iff₀ (show 0 < 2*a by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left ha hellpos.le]
  have hinv : 1/remainingSpeed d a ≤ ell := by linarith
  have hadd := add_le_add hscaled hinv
  convert hadd using 1 <;> ring

/-- The physical speed is antitone in the spatial coordinate on the
strict interior. The proof uses its actual square identity. -/
theorem beta_antitone_interior {n b x y : ℝ} (hxy : x ≤ y) (hy : |b| < n-2*y) :
    beta n b y ≤ beta n b x := by
  have hx : |b| < n-2*x := by linarith
  have hrx : 0 < n-2*x := (abs_nonneg b).trans_lt hx
  have hry : 0 < n-2*y := (abs_nonneg b).trans_lt hy
  have hmux : |mu n b x|=|b|/(n-2*x) := by
    simp only [mu,abs_div,abs_of_pos hrx]
  have hmuy : |mu n b y|=|b|/(n-2*y) := by
    simp only [mu,abs_div,abs_of_pos hry]
  have hm : |mu n b x| ≤ |mu n b y| := by
    rw [hmux,hmuy]
    exact div_le_div_of_nonneg_left (abs_nonneg b) hry (by linarith)
  have hmsq := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 hm
  simp only [sq_abs] at hmsq
  have hcx := beta_sq_add_mu_sq hrx hx
  have hcy := beta_sq_add_mu_sq hry hy
  have hBx := beta_pos hrx hx
  have hBy := beta_pos hry hy
  nlinarith

theorem remainingSpeed_le_beta {n b a x : ℝ} (ha : 0 < a)
    (hx : x ≤ (n-|b|)/2-inverseRemainingTime |b| a) :
    remainingSpeed |b| a ≤ beta n b x := by
  have hq := inverseRemainingTime_pos (abs_nonneg b) ha
  have hy : |b| < n-2*((n-|b|)/2-inverseRemainingTime |b| a) := by linarith
  have hmono := beta_antitone_interior hx hy
  rw [beta_inverseRemainingTime ha] at hmono
  exact hmono

/-- The previously checked finite-grid time remainder now has a uniform
quantitative bound with all speed hypotheses discharged by its actual
support and the explicit characteristic geometry. -/
theorem timeSecondRemainder_grid_scale {N : ℕ} {n b t p q sigma ell K M : ℝ}
    {F : ℝ → ℝ} (hell : 2 ≤ ell) (ha : ell ≤ p-(t+2)) (hpq : p ≤ q)
    (hwidth : q-t-(p-(t+2)) ≤ K*ell) (hbias : |b| ≤ ell^2)
    (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hF : ContDiff ℝ ∞ F) (h3 : ∀ y, |iteratedDeriv 3 F y| ≤ M) :
    (∑ j : Fin N, (timeSecondRemainder n b F t ((j.val:ℝ)+sigma))^2) ≤
      (16/9:ℝ)*(K*(K+1)+1)*ell*M^2 := by
  have ht : t+2 < p := by linarith
  have hapos : 0 < p-(t+2) := by linarith
  have hspeed := remainingSpeed_pos (d:=|b|) hapos
  have hraw := timeSecondRemainder_grid_bound (N:=N) (n:=n) (b:=b) (t:=t)
    (p:=p) (q:=q) (sigma:=sigma) ht hpq hband hF h3
    hspeed (fun x _ hx => remainingSpeed_le_beta hapos hx)
  have hgeo := inverse_width_speed_scale hell ha (show p-(t+2) ≤ q-t by linarith)
    hwidth (abs_nonneg b) hbias
  have hroot := Real.sqrt_pos.2 hspeed
  have hrootsq := Real.sq_sqrt hspeed.le
  have hmul := mul_le_mul_of_nonneg_left hgeo (show 0 ≤ (16/9:ℝ)*M^2 by positivity)
  apply hraw.trans
  convert hmul using 1 <;> field_simp [hspeed.ne',hroot.ne']
  all_goals try rw [hrootsq]
  all_goals ring

#print axioms remainingSpeed_mono
#print axioms inverseRemainingTime_width
#print axioms inverseRemainingTime_width_lower
#print axioms inverse_width_speed_scale
#print axioms remainingSpeed_le_beta
#print axioms timeSecondRemainder_grid_scale
end
end AiMath.Quantum.Hamming
