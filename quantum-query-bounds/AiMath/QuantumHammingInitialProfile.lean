module

public import AiMath.QuantumHammingInitialCoordinate
public import AiMath.QuantumHammingDiscretePacket

@[expose] public section

open scoped ContDiff
namespace AiMath.Quantum.Hamming
open Filter Topology
noncomputable section

/-- Initial packet in remaining-time coordinates. The zero extension removes
the nonphysical branch of the radical formula. -/
def initialProfile (n b : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0<y then Real.sqrt (beta n b (initialCoordinate n b y)) *
    f (initialCoordinate n b y) else 0

theorem continuous_initialCoordinate (n b : ℝ) :
    Continuous (initialCoordinate n b) := by
  have hc : Continuous (fun y : ℝ => |b|^2+4*y^2) :=
    continuous_const.add (continuous_const.mul (continuous_id.pow 2))
  exact continuous_const.sub
    ((Real.continuous_sqrt.comp hc).sub continuous_const |>.div_const 2)

theorem initialCoordinate_zero (n b : ℝ) :
    initialCoordinate n b 0=(n-|b|)/2 := by
  simp [initialCoordinate,inverseRemainingTime,Real.sqrt_sq_eq_abs]

theorem initialProfile_eventuallyEq {n b y : ℝ} {f : ℝ → ℝ} (hy : 0<y) :
    initialProfile n b f =ᶠ[𝓝 y]
      (fun z => Real.sqrt (beta n b (initialCoordinate n b z)) *
        f (initialCoordinate n b z)) := by
  filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
  change 0<z at hz
  simp [initialProfile,hz]

theorem contDiffAt_initialProfile_pos {n b y : ℝ} {f : ℝ → ℝ}
    (hy : 0<y) (hf : ContDiff ℝ ∞ f) :
    ContDiffAt ℝ ∞ (initialProfile n b f) y := by
  have hb := initialCoordinate_interior (n:=n) (b:=b) hy
  have hr : 0<n-2*initialCoordinate n b y := (abs_nonneg b).trans_lt hb
  have hx : ContDiffAt ℝ ∞ (initialCoordinate n b) y :=
    (contDiffAt_initialCoordinate hy).of_le le_top
  have hB : ContDiffAt ℝ ∞ (beta n b) (initialCoordinate n b y) :=
    (contDiffAt_beta hr hb).of_le le_top
  have hroot := (hB.comp y hx).sqrt (beta_pos hr hb).ne'
  exact (hroot.mul (hf.contDiffAt.comp y hx)).congr_of_eventuallyEq
    (initialProfile_eventuallyEq hy)

/-- Compact support below the initial wall makes the coordinate-zero cutoff
smooth. No analytic compact-support assumption is used. -/
theorem initialProfile_smooth {n b upper : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hzero : ∀ x, upper<x → f x=0)
    (hgap : upper<(n-|b|)/2) :
    ContDiff ℝ ∞ (initialProfile n b f) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : 0<y
  · exact contDiffAt_initialProfile_pos hy hf
  · by_cases he : y=0
    · subst y
      have hnear : ∀ᶠ z : ℝ in 𝓝 0, upper < initialCoordinate n b z := by
        apply (isOpen_lt continuous_const (continuous_initialCoordinate n b)).mem_nhds
        change upper < initialCoordinate n b 0
        simpa only [initialCoordinate_zero] using hgap
      have hz : initialProfile n b f =ᶠ[𝓝 0] (fun _ => 0) := by
        filter_upwards [hnear] with z hz
        simp [initialProfile,hzero _ hz]
      exact contDiffAt_const.congr_of_eventuallyEq hz
    · have hneg : y<0 := lt_of_le_of_ne (le_of_not_gt hy) he
      have hz : initialProfile n b f =ᶠ[𝓝 y] (fun _ => 0) := by
        filter_upwards [isOpen_Iio.mem_nhds hneg] with z hz
        change z<0 at hz
        simp [initialProfile,not_lt.mpr hz.le]
      exact contDiffAt_const.congr_of_eventuallyEq hz

theorem discreteInitialProfile_smooth {N : ℕ} {n b ell : ℝ}
    (hell : 0<ell) (hgap : 2*ell<(n-|b|)/2) :
    ContDiff ℝ ∞ (initialProfile n b (discretePacketProfile N ell)) := by
  apply initialProfile_smooth (discretePacketProfile_smooth N ell) ?_ hgap
  intro x hx
  by_contra hn
  exact (not_lt_of_ge (discretePacketProfile_band hell hn).2) hx

#print axioms initialProfile_smooth
#print axioms discreteInitialProfile_smooth
end
end AiMath.Quantum.Hamming
