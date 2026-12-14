module

public import AiMath.QuantumHammingCoefficientDerivatives

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

def remainingTime (d q : ℝ) : ℝ := Real.sqrt (q*(q+d))

def inverseRemainingTime (d s : ℝ) : ℝ := (Real.sqrt (d^2+4*s^2)-d)/2

theorem remainingTime_nonneg (d q : ℝ) : 0 ≤ remainingTime d q := Real.sqrt_nonneg _

theorem inverseRemainingTime_nonneg {d s : ℝ} (hd : 0≤d) :
    0 ≤ inverseRemainingTime d s := by
  have hr := Real.sq_sqrt (show 0≤d^2+4*s^2 by positivity)
  have hp := Real.sqrt_nonneg (d^2+4*s^2)
  unfold inverseRemainingTime
  nlinarith [sq_nonneg s]

theorem inverseRemainingTime_identity {d s : ℝ} :
    inverseRemainingTime d s*(inverseRemainingTime d s+d)=s^2 := by
  have hr := Real.sq_sqrt (show 0≤d^2+4*s^2 by positivity)
  unfold inverseRemainingTime
  nlinarith

theorem remainingTime_inverse {d s : ℝ} (hs : 0≤s) :
    remainingTime d (inverseRemainingTime d s)=s := by
  unfold remainingTime
  rw [inverseRemainingTime_identity,Real.sqrt_sq hs]

theorem inverseRemainingTime_remaining {d q : ℝ} (hd : 0≤d) (hq : 0≤q) :
    inverseRemainingTime d (remainingTime d q)=q := by
  have hqprod : 0≤q*(q+d) := mul_nonneg hq (by positivity)
  have hg := Real.sq_sqrt hqprod
  change (Real.sqrt (d^2+4*(Real.sqrt (q*(q+d)))^2)-d)/2=q
  have he : d^2+4*(Real.sqrt (q*(q+d)))^2=(2*q+d)^2 := by nlinarith
  rw [he,Real.sqrt_sq (by positivity)]
  ring

theorem inverseRemainingTime_pos {d s : ℝ} (hd : 0≤d) (hs : 0<s) :
    0 < inverseRemainingTime d s := by
  have hn := inverseRemainingTime_nonneg (s:=s) hd
  have he := inverseRemainingTime_identity (d:=d) (s:=s)
  by_contra h
  have hz : inverseRemainingTime d s=0 := le_antisymm (le_of_not_gt h) hn
  rw [hz] at he
  nlinarith

theorem hasDerivAt_inverseRemainingTime {d s : ℝ} (hs : 0<s) :
    HasDerivAt (inverseRemainingTime d)
      (2*s/Real.sqrt (d^2+4*s^2)) s := by
  have hp : 0<d^2+4*s^2 := by positivity
  have hpoly : HasDerivAt (fun y : ℝ => d^2+4*y^2) (8*s) s := by
    convert (((hasDerivAt_id s).pow 2).const_mul 4).const_add (d^2) using 1
    · funext y
      simp only [Pi.pow_apply,id_eq]
    · simp only [id_eq]
      ring
  have h := (hpoly.sqrt hp.ne').sub_const d |>.div_const 2
  convert h using 1
  · rfl
  · ring

/-- Explicit characteristics, defined only with their pre-wall meaning.
Theorems using this expression require remaining time to be positive. -/
def characteristic (n b t ξ : ℝ) : ℝ :=
  let d := |b|
  let w := (n-d)/2
  w-inverseRemainingTime d (remainingTime d (w-ξ)-t)

theorem characteristic_initial {n b ξ : ℝ} (hξ : ξ≤(n-|b|)/2) :
    characteristic n b 0 ξ=ξ := by
  unfold characteristic
  simp only [sub_zero]
  rw [inverseRemainingTime_remaining (abs_nonneg _) (by linarith)]
  ring

/-- Before wall impact the remaining-time coordinate decreases exactly by
t. No continuation of the characteristic after impact is asserted. -/
theorem characteristic_remainingTime {n b t ξ : ℝ}
    (ht : 0≤remainingTime |b| ((n-|b|)/2-ξ)-t) :
    remainingTime |b| ((n-|b|)/2-characteristic n b t ξ)=
      remainingTime |b| ((n-|b|)/2-ξ)-t := by
  unfold characteristic
  dsimp
  have he : (n-|b|)/2 - ((n-|b|)/2 -
      inverseRemainingTime |b| (remainingTime |b| ((n-|b|)/2-ξ)-t)) =
      inverseRemainingTime |b| (remainingTime |b| ((n-|b|)/2-ξ)-t) := by ring
  rw [he,remainingTime_inverse ht]

#print axioms characteristic_initial
#print axioms characteristic_remainingTime
end
end AiMath.Quantum.Hamming
