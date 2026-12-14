module

public import AiMath.QuantumHammingLocalErrorGrid
public import AiMath.QuantumHammingTimeGeometry

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section
open scoped ContDiff BigOperators

/-- The extra lattice sites in the true remainder support cost only a
fixed geometric factor. The speed is the literal characteristic speed. -/
theorem inverse_width_five_scale {d a b ell K : ℝ}
    (hell : 2 ≤ ell) (ha : ell ≤ a) (hab : a ≤ b)
    (hwidth : b-a ≤ K*ell) (hd : 0 ≤ d) (hdell : d ≤ ell^2) :
    inverseRemainingTime d b-inverseRemainingTime d a+5 ≤
      (K*(K+1)+5)*ell*remainingSpeed d a := by
  have hellpos : 0 < ell := by linarith
  have hapos : 0 < a := hellpos.trans_le ha
  have hspeed := remainingSpeed_pos (d:=d) hapos
  have hgeo := inverse_width_speed_scale hell ha hab hwidth hd hdell
  have hi := inverse_remainingSpeed_le hd hapos
  have hsmall : d/(2*a) ≤ ell/2 := by
    apply (div_le_iff₀ (show 0 < 2*a by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left ha hellpos.le]
  have hinv : 1/remainingSpeed d a ≤ ell := by linarith
  have hsum : (inverseRemainingTime d b-inverseRemainingTime d a+5)/remainingSpeed d a ≤
      (K*(K+1)+5)*ell := by
    have hm := mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℝ) ≤ 4)
    ring_nf at hgeo hm ⊢
    linarith only [hgeo,hm]
  exact (div_le_iff₀ hspeed).1 hsum

/-- Actual two-step grid error after the explicit geometric support
width is supplied. The factor Bmax is retained as a square of the norm. -/
theorem vectorTwoStepRemainder_grid_scale {N : ℕ} {n b t p q sigma ell B Bmax D C K : ℝ}
    {F : ℝ → ℝ} (ht : t < p) (hpq : p ≤ q)
    (hell : 0 < ell) (hB : 0 < B) (hD : 0 < D) (hC : 0 ≤ C) (hBcap : Bmax ≤ 2)
    (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hgeom : transportJetGeometry n b B Bmax D
      (Set.Icc (((n-|b|)/2-inverseRemainingTime |b| (q-t))-4)
        (((n-|b|)/2-inverseRemainingTime |b| (p-t))+4)))
    (hF : ContDiff ℝ ∞ F)
    (hjets : ∀ i ≤ 3, ∀ z, |iteratedDeriv i F z| ≤ C/(ell^i*Real.sqrt ell))
    (hwidth : inverseRemainingTime |b| (q-t)-inverseRemainingTime |b| (p-t)+5 ≤ K*ell*B) :
    let u := vectorPacket n b (zeroExtendedTransportProfile n b F t)
    (∑ j : Fin N,
      (((vectorTwoStepRemainder n b u ((j.val:ℝ)+sigma)).1)^2+
        ((vectorTwoStepRemainder n b u ((j.val:ℝ)+sigma)).2)^2)) ≤
      (10000000*C)^2*K*Bmax^2*(localPacketRate ell B D)^6 := by
  have hraw := vectorTwoStepRemainder_grid_bound (N:=N) (sigma:=sigma)
    ht hpq hell hB hD hC hBcap hband hgeom hF hjets
  have hm := mul_le_mul_of_nonneg_right hwidth
    (sq_nonneg (10000000*Bmax*localPacketHeight ell B C*(localPacketRate ell B D)^3))
  apply hraw.trans
  apply hm.trans_eq
  unfold localPacketHeight
  have hSell := Real.sqrt_pos.2 hell
  have hSB := Real.sqrt_pos.2 hB
  have hSellSq := Real.sq_sqrt hell.le
  have hSBSq := Real.sq_sqrt hB.le
  generalize Real.sqrt ell=se at *
  generalize Real.sqrt B=sb at *
  rw [← hSellSq,← hSBSq]
  field_simp [hSell.ne',hSB.ne'] <;> ring

/-- Reducing the cubic local rate to the terms used by the checked
integral envelope is legitimate only with a positive macroscopic gap. -/
theorem localPacketRate_cube_le {ell B D : ℝ} (hell : 0 < ell) (hB : 0 < B)
    (hD : 1 ≤ D) :
    (localPacketRate ell B D)^3 ≤ 4*(1/(ell*B)^3+1/D^2) := by
  let a := 1/(ell*B)
  let d := 1/D
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hdpos : 0 < D := by linarith
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := by
    dsimp [d]
    exact (div_le_iff₀ hdpos).2 (by simpa using hD)
  have hc : (a+d)^3 ≤ 4*(a^3+d^3) := by
    nlinarith [mul_nonneg (sq_nonneg (a-d)) (add_nonneg ha hd)]
  have hd3 : d^3 ≤ d^2 := by nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hd1)]
  change (a+d)^3 ≤ _
  have hh : (a+d)^3 ≤ 4*(a^3+d^2) := by linarith
  convert hh using 1 <;> dsimp [a,d] <;> ring

#print axioms inverse_width_five_scale
#print axioms vectorTwoStepRemainder_grid_scale
#print axioms localPacketRate_cube_le
end
end AiMath.Quantum.Hamming
