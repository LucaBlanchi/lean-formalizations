module

public import AiMath.QuantumHammingLocalErrorGridScale
public import AiMath.QuantumHammingLocalErrorBandGeometry

@[expose] public section

set_option maxHeartbeats 1000000
namespace AiMath.Quantum.Hamming
noncomputable section
open scoped ContDiff BigOperators

/-- Chosen before the dimension, bias, packet width and time. -/
def spatialRemainderSquareConstant (C K : ℝ) : ℝ :=
  (10000000*C)^2 * (2*(K*(K+1)+5)) * (2*(K+1))^2 * 32^2

/-- The actual spatial remainder, retaining the square of the speed.
All coefficient geometry is instantiated from the characteristic. -/
theorem vectorTwoStepRemainder_actual_grid_scale
    {N : ℕ} {n b t p q sigma ell C K : ℝ} {F : ℝ → ℝ}
    (hell : 2 ≤ ell) (ha : ell ≤ p-t) (hpq : p ≤ q)
    (hK : 0 ≤ K) (hwidth : q-p ≤ K*ell) (hdell : |b| ≤ ell^2)
    (hclear : 8 ≤ inverseRemainingTime |b| (p-t)) (hC : 0 ≤ C)
    (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hF : ContDiff ℝ ∞ F)
    (hjets : ∀ i ≤ 3, ∀ z, |iteratedDeriv i F z| ≤ C/(ell^i*Real.sqrt ell)) :
    let B := remainingSpeed |b| (p-t)
    let D := inverseRemainingTime |b| (p-t)
    let u := vectorPacket n b (zeroExtendedTransportProfile n b F t)
    (∑ j : Fin N, (((vectorTwoStepRemainder n b u ((j.val:ℝ)+sigma)).1)^2+
      ((vectorTwoStepRemainder n b u ((j.val:ℝ)+sigma)).2)^2)) ≤
      spatialRemainderSquareConstant C K * B^2 * (1/(ell*B)^3+1/D^2)^2 := by
  let B := remainingSpeed |b| (p-t)
  let D := inverseRemainingTime |b| (p-t)
  let Bs := remainingSpeed |b| (q-t)
  let G := K*(K+1)+5
  let E := 1/(ell*B)^3+1/D^2
  have hellpos : 0 < ell := by linarith
  have hapos : 0 < p-t := hellpos.trans_le ha
  have hab : p-t ≤ q-t := by linarith
  have hB : 0 < B := remainingSpeed_pos hapos
  have hBs : 0 < Bs := remainingSpeed_pos (hapos.trans_le hab)
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hparams := remaining_band_parameters hapos hab hclear
  have hgeometry := remaining_band_transportJetGeometry (n:=n) hapos hab hclear
  have hw : q-t-(p-t) ≤ K*ell := by linarith
  have hgridWidth := inverse_width_five_scale hell ha hab hw (abs_nonneg b) hdell
  have hgridWidth' : inverseRemainingTime |b| (q-t)-inverseRemainingTime |b| (p-t)+5 ≤
      (2*G)*ell*(B/2) := by
    convert hgridWidth using 1 <;> dsimp [G,B] <;> ring
  have hraw := vectorTwoStepRemainder_grid_scale (N:=N) (sigma:=sigma)
    (n:=n) (b:=b) (t:=t) (p:=p) (q:=q) (ell:=ell) (C:=C)
    (B:=B/2) (Bmax:=2*Bs) (D:=D/2) (K:=2*G)
    (show t<p by linarith only [hapos]) hpq hellpos hparams.1 (by dsimp [D]; linarith) hC hparams.2.2
    hband hgeometry hF hjets hgridWidth'
  have hratio : (q-t)/(p-t) ≤ K+1 := by
    apply (div_le_iff₀ hapos).2
    have hk := mul_le_mul_of_nonneg_left ha hK
    nlinarith only [hwidth,hk]
  have hspeed : Bs ≤ (K+1)*B := by
    exact (remainingSpeed_ratio hapos hab).trans
      (mul_le_mul_of_nonneg_right hratio hB.le)
  have hcube := localPacketRate_cube_le hellpos hB hD
  have hrates : localPacketRate ell (B/2) (D/2)=2*localPacketRate ell B D := by
    unfold localPacketRate
    field_simp [hB.ne',hellpos.ne',show D ≠ 0 by linarith]
    <;> ring
  have hrate : (localPacketRate ell (B/2) (D/2))^3 ≤ 32*E := by
    rw [hrates,mul_pow]
    dsimp [E]
    linarith only [hcube]
  have hrateNon : 0 ≤ (localPacketRate ell (B/2) (D/2))^3 := by
    unfold localPacketRate
    positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hrateSq := (sq_le_sq₀ hrateNon (by positivity : 0 ≤ 32*E)).2 hrate
  have hspeedSq := (sq_le_sq₀ (by positivity : 0 ≤ 2*Bs)
    (by positivity : 0 ≤ (2*(K+1))*B)).2 (show 2*Bs ≤ (2*(K+1))*B by nlinarith only [hspeed])
  have hG : 0 ≤ 2*G := by dsimp [G]; positivity
  have hcoef : 0 ≤ (10000000*C)^2*(2*G) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hspeedSq hcoef
  have h2 := mul_le_mul_of_nonneg_right h1
    (show 0 ≤ ((localPacketRate ell (B/2) (D/2))^3)^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hrateSq
    (show 0 ≤ (10000000*C)^2*(2*G)*((2*(K+1))*B)^2 by positivity)
  change _ ≤ spatialRemainderSquareConstant C K*B^2*E^2
  apply hraw.trans
  calc
    _ = ((10000000*C)^2*(2*G)*(2*Bs)^2)*
        ((localPacketRate ell (B/2) (D/2))^3)^2 := by ring
    _ ≤ ((10000000*C)^2*(2*G)*((2*(K+1))*B)^2)*
        ((localPacketRate ell (B/2) (D/2))^3)^2 := h2
    _ ≤ ((10000000*C)^2*(2*G)*((2*(K+1))*B)^2)*(32*E)^2 := h3
    _ = _ := by unfold spatialRemainderSquareConstant; dsimp [G]; ring

#print axioms vectorTwoStepRemainder_actual_grid_scale
end
end AiMath.Quantum.Hamming
