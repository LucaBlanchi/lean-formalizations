module

public import AiMath.QuantumHammingConsistencyTaylor
public import AiMath.QuantumHammingTransportSupport
public import Mathlib.Tactic.Abel

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

def vectorCoin (n b : ℝ) (u : ℝ → ℝ × ℝ) : ℝ → ℝ × ℝ :=
  fun x => coinAt n b x (u x)

def vectorFirst (n b : ℝ) (u : ℝ → ℝ × ℝ) : ℝ → ℝ × ℝ :=
  fun x => differentialFirst n b (fun y => (u y).1) (fun y => (u y).2) x

def vectorSecond (n b : ℝ) (u : ℝ → ℝ × ℝ) : ℝ → ℝ × ℝ :=
  fun x => differentialSecond n b (fun y => (u y).1) (fun y => (u y).2) x

def vectorSpatialRemainder (n b : ℝ) (u : ℝ → ℝ × ℝ) : ℝ → ℝ × ℝ :=
  radialStride n b 1 u-vectorCoin n b u-vectorFirst n b u-vectorSecond n b u

theorem radialStride_sub (n b h : ℝ) (u v : ℝ → ℝ × ℝ) :
    radialStride n b h (u-v)=radialStride n b h u-radialStride n b h v := by
  funext x
  ext <;> dsimp [radialStride] <;> ring

theorem vectorSpatialRemainder_apply (n b x : ℝ) (u : ℝ → ℝ × ℝ) :
    vectorSpatialRemainder n b u x=
      spatialSecondRemainder n b (fun y => (u y).1) (fun y => (u y).2) x := by
  ext <;> rfl

/-- Source's exact spatial remainder decomposition. It uses only the
linear finite stencil, not global linearity of the derivative operator on
nondifferentiable functions. No norm estimate or Taylor bound is assumed. -/
def vectorTwoStepRemainder (n b : ℝ) (u : ℝ → ℝ × ℝ) : ℝ → ℝ × ℝ :=
  radialStride n b 1 (vectorSpatialRemainder n b u)+
    vectorSpatialRemainder n b (vectorCoin n b u)+
    (radialStride n b 1 (vectorFirst n b u)-vectorCoin n b (vectorFirst n b u)-
      vectorFirst n b (vectorFirst n b u))+
    (radialStride n b 1 (vectorSecond n b u)-vectorCoin n b (vectorSecond n b u))

theorem radialStride_two_step_expansion (n b : ℝ) (u : ℝ → ℝ × ℝ) :
    radialStride n b 1 (radialStride n b 1 u)=
      vectorCoin n b (vectorCoin n b u)+
      vectorCoin n b (vectorFirst n b u)+vectorFirst n b (vectorCoin n b u)+
      vectorCoin n b (vectorSecond n b u)+vectorSecond n b (vectorCoin n b u)+
      vectorFirst n b (vectorFirst n b u)+vectorTwoStepRemainder n b u := by
  unfold vectorTwoStepRemainder vectorSpatialRemainder
  rw [radialStride_sub,radialStride_sub,radialStride_sub]
  abel

def vectorPacket (n b : ℝ) (f : ℝ → ℝ) : ℝ → ℝ × ℝ :=
  fun x => (chiUp n b x*f x,chiDown n b x*f x)

/-- The physical-domain packet is a positive coin eigenvector globally:
outside the physical half-line the scalar profile is zero, so no false
extension of the interior unit-circle relation is used there. -/
theorem vectorCoin_packet_eq {n b : ℝ} {f : ℝ → ℝ}
    (hzero : ∀ x, (n-|b|)/2≤x → f x=0) :
    vectorCoin n b (vectorPacket n b f)=vectorPacket n b f := by
  funext x
  by_cases hx : x<(n-|b|)/2
  · have hb : |b|<n-2*x := by linarith
    have hr : 0<n-2*x := (abs_nonneg b).trans_lt hb
    apply Prod.ext
    · dsimp [vectorCoin,vectorPacket,coinAt]
      calc
        _ = (beta n b x*chiUp n b x+mu n b x*chiDown n b x)*f x := by ring
        _ = _ := by rw [coin_chi_up hr hb]
    · dsimp [vectorCoin,vectorPacket,coinAt]
      calc
        _ = (mu n b x*chiUp n b x-beta n b x*chiDown n b x)*f x := by ring
        _ = _ := by rw [coin_chi_down hr hb]
  · have hz := hzero x (le_of_not_gt hx)
    simp [vectorCoin,vectorPacket,coinAt,hz]

theorem vectorCoin_zeroExtended_packet_eq (n b t : ℝ) (F : ℝ → ℝ) :
    vectorCoin n b (vectorPacket n b (zeroExtendedTransportProfile n b F t))=
      vectorPacket n b (zeroExtendedTransportProfile n b F t) := by
  apply vectorCoin_packet_eq
  intro x hx
  simp [zeroExtendedTransportProfile,not_lt.mpr hx]

/-- Exact two-step assembly after the eigenvector identity. The physical
norm/isometry argument and quantitative derivative/grid estimates are still
needed before deriving the accumulated walk error. -/
theorem radialStride_two_step_eigen_expansion {n b : ℝ} {u : ℝ → ℝ × ℝ}
    (hC : vectorCoin n b u=u) :
    radialStride n b 1 (radialStride n b 1 u)=
      u+vectorCoin n b (vectorFirst n b u)+vectorFirst n b u+
      vectorCoin n b (vectorSecond n b u)+vectorSecond n b u+
      vectorFirst n b (vectorFirst n b u)+vectorTwoStepRemainder n b u := by
  simpa only [hC] using radialStride_two_step_expansion n b u

#print axioms radialStride_two_step_expansion
#print axioms vectorCoin_zeroExtended_packet_eq
#print axioms radialStride_two_step_eigen_expansion

end
end AiMath.Quantum.Hamming
