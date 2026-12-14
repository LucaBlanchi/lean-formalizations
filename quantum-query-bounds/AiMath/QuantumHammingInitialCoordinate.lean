module

public import AiMath.QuantumHammingCharacteristicODE
public import AiMath.QuantumHammingConsistencySecondCoin
public import AiMath.QuantumHammingConsistencySmooth

@[expose] public section

set_option maxHeartbeats 600000
namespace AiMath.Quantum.Hamming
open Filter Topology
noncomputable section

def initialCoordinate (n b y : ℝ) : ℝ :=
  (n-|b|)/2-inverseRemainingTime |b| y

theorem initialCoordinate_interior {n b y : ℝ} (hy : 0<y) :
    |b|<n-2*initialCoordinate n b y := by
  have hq := inverseRemainingTime_pos (abs_nonneg b) hy
  dsimp [initialCoordinate]
  linarith

theorem contDiffAt_initialCoordinate {n b y : ℝ} (hy : 0<y) :
    ContDiffAt ℝ ⊤ (initialCoordinate n b) y := by
  have hp : 0 < |b|^2+4*y^2 := by positivity
  have hc : ContDiffAt ℝ ⊤ (fun z : ℝ => |b|^2+4*z^2) y :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2))
  have hs := hc.sqrt hp.ne'
  have hi : ContDiffAt ℝ ⊤ (inverseRemainingTime |b|) y :=
    (hs.sub (contDiffAt_const (c:=|b|))).div_const 2
  exact contDiffAt_const.sub hi

theorem hasDerivAt_initialCoordinate {n b y : ℝ} (hy : 0<y) :
    HasDerivAt (initialCoordinate n b) (-beta n b (initialCoordinate n b y)) y := by
  have h := (hasDerivAt_inverseRemainingTime (d:=|b|) hy).const_sub ((n-|b|)/2)
  have hb := beta_inverseRemainingTime (n:=n) (b:=b) hy
  convert h using 1
  · rfl
  · change -beta n b ((n-|b|)/2-inverseRemainingTime |b| y)=_
    rw [hb]

theorem hasDerivAt_deriv_initialCoordinate {n b y : ℝ} (hy : 0<y) :
    HasDerivAt (deriv (initialCoordinate n b))
      (beta n b (initialCoordinate n b y)*deriv (beta n b) (initialCoordinate n b y)) y := by
  have hb := initialCoordinate_interior (n:=n) (b:=b) hy
  have hr : 0<n-2*initialCoordinate n b y := (abs_nonneg b).trans_lt hb
  have hB := (hasDerivAt_beta hr hb).differentiableAt.hasDerivAt
  have hh := (hB.comp y (hasDerivAt_initialCoordinate hy)).neg
  have heq : deriv (initialCoordinate n b) =ᶠ[𝓝 y]
      (fun z => -beta n b (initialCoordinate n b z)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
    exact (hasDerivAt_initialCoordinate hz).deriv
  have h := hh.congr_of_eventuallyEq heq
  convert h using 1
  · try dsimp only [Pi.neg_apply,Pi.mul_apply,Function.comp_apply]
    ring

theorem hasDerivAt_secondDeriv_initialCoordinate {n b y : ℝ} (hy : 0<y) :
    HasDerivAt (deriv (deriv (initialCoordinate n b)))
      (-(beta n b (initialCoordinate n b y))^2 *
          deriv (deriv (beta n b)) (initialCoordinate n b y) -
        beta n b (initialCoordinate n b y) *
          (deriv (beta n b) (initialCoordinate n b y))^2) y := by
  have hb := initialCoordinate_interior (n:=n) (b:=b) hy
  have hr : 0<n-2*initialCoordinate n b y := (abs_nonneg b).trans_lt hb
  have hB := (hasDerivAt_beta hr hb).differentiableAt.hasDerivAt
  have hB' := (hasDerivAt_deriv_beta hr hb).differentiableAt.hasDerivAt
  have hx := hasDerivAt_initialCoordinate (n:=n) (b:=b) hy
  have hh := (hB.comp y hx).mul (hB'.comp y hx)
  have heq : deriv (deriv (initialCoordinate n b)) =ᶠ[𝓝 y]
      (fun z => beta n b (initialCoordinate n b z) *
        deriv (beta n b) (initialCoordinate n b z)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
    exact (hasDerivAt_deriv_initialCoordinate hz).deriv
  have h := hh.congr_of_eventuallyEq heq
  convert h using 1
  · try dsimp only [Pi.neg_apply,Pi.mul_apply,Function.comp_apply]
    ring

#print axioms hasDerivAt_initialCoordinate
#print axioms hasDerivAt_deriv_initialCoordinate
#print axioms hasDerivAt_secondDeriv_initialCoordinate

end
end AiMath.Quantum.Hamming
