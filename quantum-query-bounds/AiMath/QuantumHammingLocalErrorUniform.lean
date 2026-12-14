module

public import AiMath.QuantumHammingLocalErrorFieldSmooth
public import AiMath.QuantumHammingLocalErrorLowerNorm
public import AiMath.QuantumHammingLocalErrorStencilNorm

@[expose] public section

set_option maxHeartbeats 1500000
namespace AiMath.Quantum.Hamming
open Set
noncomputable section
open scoped ContDiff

/-- Literal coefficient and domain bounds on the indicated physical
interval. These contain no error/remainder estimate. -/
def transportJetGeometry (n b B Bmax D : ℝ) (s : Set ℝ) : Prop :=
  ∀ y ∈ s, |b| < n-2*y ∧ B ≤ beta n b y ∧ beta n b y ≤ Bmax ∧ D ≤ interiorGap n b y

private theorem inverse_gap_le_rate {n b y ell B D : ℝ}
    (hell : 0 < ell) (hB : 0 < B) (hD : 0 < D) (hyD : D ≤ interiorGap n b y) :
    1/interiorGap n b y ≤ localPacketRate ell B D := by
  have hi := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) hD hyD
  have hn : 0 ≤ 1/(ell*B) := by positivity
  unfold localPacketRate
  linarith

private theorem zero_profile_smooth {n b t y : ℝ} {F : ℝ → ℝ}
    (hby : |b| < n-2*y) (hF : ContDiff ℝ ∞ F) :
    ContDiffAt ℝ ∞ (zeroExtendedTransportProfile n b F t) y :=
  (contDiffAt_transportProfile hby hF).congr_of_eventuallyEq
    (zeroExtendedTransportProfile_eventuallyEq hby)

/-- The order-one Taylor residual evaluated on the actual D1 packet.
All derivative-size inputs are discharged by actual F0 jets and geometry. -/
theorem first_operator_uniform_bound {n b t x ell B Bmax D C : ℝ} {F : ℝ → ℝ}
    (hell : 0 < ell) (hB : 0 < B) (hD : 0 < D) (hC : 0 ≤ C)
    (hgeom : transportJetGeometry n b B Bmax D (Icc (x-1) (x+1)))
    (hF : ContDiff ℝ ∞ F)
    (hjets : ∀ i ≤ 3, ∀ z, |iteratedDeriv i F z| ≤ C/(ell^i*Real.sqrt ell)) :
    let u := vectorPacket n b (zeroExtendedTransportProfile n b F t)
    realPairL1 (spatialFirstRemainder n b
      (fun y => (vectorFirst n b u y).1) (fun y => (vectorFirst n b u y).2) x) ≤
      2000000*Bmax^2*localPacketHeight ell B C*(localPacketRate ell B D)^3 := by
  let u := vectorPacket n b (zeroExtendedTransportProfile n b F t)
  let H := localPacketHeight ell B C
  let A := localPacketRate ell B D
  have hH : 0 ≤ H := by dsimp [H,localPacketHeight]; positivity
  have hA : 0 ≤ A := by dsimp [A,localPacketRate]; positivity
  have hxI : x ∈ Icc (x-1) (x+1) := ⟨by linarith,by linarith⟩
  obtain ⟨hbx,hBlo,hBhi,hDlo⟩ := hgeom x hxI
  have hBmax : 0 < Bmax := (beta_pos ((abs_nonneg b).trans_lt hbx) hbx).trans_le hBhi
  have hop y (hy : y ∈ Icc (x-1) (x+1)) := by
    obtain ⟨hby,hylo,hyhi,hyD⟩ := hgeom y hy
    exact zeroExtended_operator_scalarJetBounds (t:=t) hby hell hB hD hC hylo hyhi hyD hF hjets
  have hsm y (hy : y ∈ Icc (x-1) (x+1)) :=
    operator_fields_contDiffAt (hgeom y hy).1 (zero_profile_smooth (t:=t) (hgeom y hy).1 hF)
  have hU : ContDiffOn ℝ 2 (fun y => beta n b y*(vectorFirst n b u y).1) (Icc (x-1) (x+1)) := by
    intro y hy
    exact (hsm y hy).1.contDiffWithinAt
  have hM : ContDiffOn ℝ 2 (mu n b) (Icc (x-1) (x+1)) := by
    intro y hy
    have hr : 0 < n-2*y := (abs_nonneg b).trans_lt (hgeom y hy).1
    exact ((contDiffAt_mu hr.ne').of_le le_top).contDiffWithinAt
  have hDown : ContDiffOn ℝ 2 (fun y => (vectorFirst n b u y).2) (Icc (x-1) (x+1)) := by
    intro y hy
    exact (hsm y hy).2.1.contDiffWithinAt
  have hU2 : ∀ y ∈ Icc (x-1) (x+1),
      |iteratedDeriv 2 (fun z => beta n b z*(vectorFirst n b u z).1) y| ≤ 3686400*Bmax^2*H*A^3 := by
    intro y hy
    have hj := (hop y hy).1 2 (by norm_num)
    convert hj using 1 <;> ring
  have hDown2 : ∀ y ∈ Icc (x-1) (x+1),
      |iteratedDeriv 2 (fun z => (vectorFirst n b u z).2) y| ≤ 12800*Bmax*H*A^3 := by
    intro y hy
    have hj := (hop y hy).2.1 2 (by norm_num)
    convert hj using 1 <;> ring
  have hMu2 : ∀ y ∈ Icc (x-1) (x+1), |iteratedDeriv 2 (mu n b) y| ≤ 8*Bmax*A^2 := by
    intro y hy
    obtain ⟨hby,hylo,hyhi,hyD⟩ := hgeom y hy
    have hj := (actual_coefficient_scalarJetBounds hby hA
      (inverse_gap_le_rate hell hB hD hyD) hyhi).2.1 1 (by norm_num)
    convert hj using 1
    all_goals try simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    all_goals ring
  have hDown0 : |(vectorFirst n b u x).2| ≤ 12800*Bmax*H*A := by
    have hj := (hop x hxI).2.1 0 (by norm_num)
    simpa only [iteratedDeriv_zero,pow_zero,mul_one] using hj
  have ht := spatialFirstRemainder_l1_bound (up:=fun y => (vectorFirst n b u y).1)
    (down:=fun y => (vectorFirst n b u y).2) hbx hU hM hDown hU2 hMu2 hDown2
  have hm := mul_le_mul_of_nonneg_right hDown0 (show 0 ≤ 8*Bmax*A^2 by positivity)
  have hβ := mul_le_mul_of_nonneg_right hBhi (show 0 ≤ 12800*Bmax*H*A^3 by positivity)
  have hn : 0 ≤ Bmax^2*H*A^3 := by positivity
  change |(spatialFirstRemainder n b _ _ x).1|+|(spatialFirstRemainder n b _ _ x).2| ≤ _
  ring_nf at ht hm hβ ⊢
  nlinarith only [ht,hm,hβ,hn]

/-- The order-zero Taylor residual evaluated on the actual D2 packet. -/
theorem second_operator_uniform_bound {n b t x ell B Bmax D C : ℝ} {F : ℝ → ℝ}
    (hell : 0 < ell) (hB : 0 < B) (hD : 0 < D) (hC : 0 ≤ C)
    (hgeom : transportJetGeometry n b B Bmax D (Icc (x-1) (x+1)))
    (hF : ContDiff ℝ ∞ F)
    (hjets : ∀ i ≤ 3, ∀ z, |iteratedDeriv i F z| ≤ C/(ell^i*Real.sqrt ell)) :
    let u := vectorPacket n b (zeroExtendedTransportProfile n b F t)
    realPairL1 (spatialZeroRemainder n b
      (fun y => (vectorSecond n b u y).1) (fun y => (vectorSecond n b u y).2) x) ≤
      1000000*Bmax^2*localPacketHeight ell B C*(localPacketRate ell B D)^3 := by
  let u := vectorPacket n b (zeroExtendedTransportProfile n b F t)
  let H := localPacketHeight ell B C
  let A := localPacketRate ell B D
  have hH : 0 ≤ H := by dsimp [H,localPacketHeight]; positivity
  have hA : 0 ≤ A := by dsimp [A,localPacketRate]; positivity
  have hxI : x ∈ Icc (x-1) (x+1) := ⟨by linarith,by linarith⟩
  obtain ⟨hbx,hBlo,hBhi,hDlo⟩ := hgeom x hxI
  have hBmax : 0 < Bmax := (beta_pos ((abs_nonneg b).trans_lt hbx) hbx).trans_le hBhi
  have hop y (hy : y ∈ Icc (x-1) (x+1)) := by
    obtain ⟨hby,hylo,hyhi,hyD⟩ := hgeom y hy
    exact zeroExtended_operator_scalarJetBounds (t:=t) hby hell hB hD hC hylo hyhi hyD hF hjets
  have hsm y (hy : y ∈ Icc (x-1) (x+1)) :=
    operator_fields_contDiffAt (hgeom y hy).1 (zero_profile_smooth (t:=t) (hgeom y hy).1 hF)
  have hU : ContDiffOn ℝ 1 (fun y => beta n b y*(vectorSecond n b u y).1) (Icc (x-1) (x+1)) := by
    intro y hy
    exact (hsm y hy).2.2.1.contDiffWithinAt
  have hM : ContDiffOn ℝ 1 (mu n b) (Icc (x-1) (x+1)) := by
    intro y hy
    have hr : 0 < n-2*y := (abs_nonneg b).trans_lt (hgeom y hy).1
    exact ((contDiffAt_mu hr.ne').of_le le_top).contDiffWithinAt
  have hDown : ContDiffOn ℝ 1 (fun y => (vectorSecond n b u y).2) (Icc (x-1) (x+1)) := by
    intro y hy
    exact (hsm y hy).2.2.2.contDiffWithinAt
  have hU1 : ∀ y ∈ Icc (x-1) (x+1),
      |iteratedDeriv 1 (fun z => beta n b z*(vectorSecond n b u z).1) y| ≤ 870400*Bmax^2*H*A^3 := by
    intro y hy
    have hj := (hop y hy).2.2.1 1 (by norm_num)
    convert hj using 1 <;> ring
  have hDown1 : ∀ y ∈ Icc (x-1) (x+1),
      |iteratedDeriv 1 (fun z => (vectorSecond n b u z).2) y| ≤ 3200*Bmax*H*A^3 := by
    intro y hy
    have hj := (hop y hy).2.2.2 1 (by norm_num)
    convert hj using 1 <;> ring
  have hMu1 : ∀ y ∈ Icc (x-1) (x+1), |iteratedDeriv 1 (mu n b) y| ≤ 8*Bmax*A := by
    intro y hy
    obtain ⟨hby,hylo,hyhi,hyD⟩ := hgeom y hy
    have hj := (actual_coefficient_scalarJetBounds hby hA
      (inverse_gap_le_rate hell hB hD hyD) hyhi).2.1 0 (by norm_num)
    simpa only [iteratedDeriv_one,iteratedDeriv_zero,pow_zero,mul_one] using hj
  have hDown0 : |(vectorSecond n b u x).2| ≤ 3200*Bmax*H*A^2 := by
    have hj := (hop x hxI).2.2.2 0 (by norm_num)
    simpa only [iteratedDeriv_zero,pow_zero,mul_one] using hj
  have ht := spatialZeroRemainder_l1_bound (up:=fun y => (vectorSecond n b u y).1)
    (down:=fun y => (vectorSecond n b u y).2) hbx hU hM hDown hU1 hMu1 hDown1
  have hm := mul_le_mul_of_nonneg_right hDown0 (show 0 ≤ 8*Bmax*A by positivity)
  have hβ := mul_le_mul_of_nonneg_right hBhi (show 0 ≤ 3200*Bmax*H*A^3 by positivity)
  have hn : 0 ≤ Bmax^2*H*A^3 := by positivity
  change |(spatialZeroRemainder n b _ _ x).1|+|(spatialZeroRemainder n b _ _ x).2| ≤ _
  ring_nf at ht hm hβ ⊢
  nlinarith only [ht,hm,hβ,hn]

/-- The order-two remainder on the actual original packet, with a
uniform speed prefactor retained across the entire Taylor interval. -/
theorem spatial_packet_uniform_bound {n b t x ell B Bmax D C : ℝ} {F : ℝ → ℝ}
    (hell : 0 < ell) (hB : 0 < B) (hD : 0 < D) (hC : 0 ≤ C)
    (hgeom : transportJetGeometry n b B Bmax D (Icc (x-1) (x+1)))
    (hF : ContDiff ℝ ∞ F)
    (hjets : ∀ i ≤ 3, ∀ z, |iteratedDeriv i F z| ≤ C/(ell^i*Real.sqrt ell)) :
    let u := vectorPacket n b (zeroExtendedTransportProfile n b F t)
    realPairL1 (vectorSpatialRemainder n b u x) ≤
      5000*Bmax*localPacketHeight ell B C*(localPacketRate ell B D)^3 := by
  let u := vectorPacket n b (zeroExtendedTransportProfile n b F t)
  let H := localPacketHeight ell B C
  let A := localPacketRate ell B D
  have hH : 0 ≤ H := by dsimp [H,localPacketHeight]; positivity
  have hA : 0 ≤ A := by dsimp [A,localPacketRate]; positivity
  have hxI : x ∈ Icc (x-1) (x+1) := ⟨by linarith,by linarith⟩
  obtain ⟨hbx,hBlo,hBhi,hDlo⟩ := hgeom x hxI
  have hBmax : 0 < Bmax := (beta_pos ((abs_nonneg b).trans_lt hbx) hbx).trans_le hBhi
  have hp y (hy : y ∈ Icc (x-1) (x+1)) := by
    obtain ⟨hby,hylo,hyhi,hyD⟩ := hgeom y hy
    exact zeroExtended_packet_scalarJetBounds (t:=t) hby hell hB hD hC hylo hyD hF hjets
  have hU : ContDiffOn ℝ 3 (fun y => beta n b y*(u y).1) (Icc (x-1) (x+1)) := by
    intro y hy
    have hby := (hgeom y hy).1
    have hr : 0 < n-2*y := (abs_nonneg b).trans_lt hby
    have hBeta : ContDiffAt ℝ ∞ (beta n b) y := (contDiffAt_beta hr hby).of_le le_top
    have hUp := packetUp_contDiffAt hby (zero_profile_smooth (t:=t) hby hF)
    exact ((hBeta.mul hUp).of_le (by simp)).contDiffWithinAt
  have hM : ContDiffOn ℝ 3 (mu n b) (Icc (x-1) (x+1)) := by
    intro y hy
    have hr : 0 < n-2*y := (abs_nonneg b).trans_lt (hgeom y hy).1
    exact ((contDiffAt_mu hr.ne').of_le le_top).contDiffWithinAt
  have hDown : ContDiffOn ℝ 3 (fun y => (u y).2) (Icc (x-1) (x+1)) := by
    intro y hy
    have hby := (hgeom y hy).1
    exact ((packetDown_contDiffAt hby (zero_profile_smooth (t:=t) hby hF)).of_le
      (by simp)).contDiffWithinAt
  have hU3 : ∀ y ∈ Icc (x-1) (x+1),
      |iteratedDeriv 3 (fun z => beta n b z*(u z).1) y| ≤ 25600*Bmax*H*A^3 := by
    intro y hy
    obtain ⟨hby,hylo,hyhi,hyD⟩ := hgeom y hy
    have hr : 0 < n-2*y := (abs_nonneg b).trans_lt hby
    have hBc : ContDiffAt ℝ 3 (beta n b) y := (contDiffAt_beta hr hby).of_le le_top
    have hUc : ContDiffAt ℝ 3 (packetUp n b (zeroExtendedTransportProfile n b F t)) y :=
      (packetUp_contDiffAt hby (zero_profile_smooth (t:=t) hby hF)).of_le (by simp)
    have hBj := (actual_coefficient_scalarJetBounds hby hA
      (inverse_gap_le_rate hell hB hD hyD) hyhi).1
    have hJ := scalarJetBound.mul hBc hUc hBj (hp y hy).1 hA
    have hv := hJ 3 (by norm_num)
    change |iteratedDeriv 3 (beta n b*packetUp n b (zeroExtendedTransportProfile n b F t)) y| ≤
      25600*Bmax*(localPacketHeight ell B C)*A^3
    have hheight : (2:ℝ)^3*(32*Bmax)*(100*localPacketHeight ell B C)*A^3=
        25600*Bmax*localPacketHeight ell B C*A^3 := by ring
    rw [hheight] at hv
    exact hv
  have hDown3 : ∀ y ∈ Icc (x-1) (x+1),
      |iteratedDeriv 3 (fun z => (u z).2) y| ≤ 100*H*A^3 := by
    intro y hy
    exact (hp y hy).2 3 (by norm_num)
  have hMu3 : ∀ y ∈ Icc (x-1) (x+1), |iteratedDeriv 3 (mu n b) y| ≤ 8*Bmax*A^3 := by
    intro y hy
    obtain ⟨hby,hylo,hyhi,hyD⟩ := hgeom y hy
    have hv := (actual_coefficient_scalarJetBounds hby hA
      (inverse_gap_le_rate hell hB hD hyD) hyhi).2.1 2 (by norm_num)
    convert hv using 1
    all_goals try simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    all_goals ring
  have hDown0 : |(u x).2| ≤ 100*H := by
    change |packetDown n b (zeroExtendedTransportProfile n b F t) x| ≤
      100*(localPacketHeight ell B C)
    have hv := (hp x hxI).2 0 (by norm_num)
    simpa only [iteratedDeriv_zero,pow_zero,mul_one] using hv
  have ht := spatialSecondRemainder_l1_bound (up:=fun y => (u y).1)
    (down:=fun y => (u y).2) hbx hU hM hDown hU3 hMu3 hDown3
  have hm := mul_le_mul_of_nonneg_right hDown0 (show 0 ≤ 8*Bmax*A^3 by positivity)
  have hβ := mul_le_mul_of_nonneg_right hBhi (show 0 ≤ 100*H*A^3 by positivity)
  have hn : 0 ≤ Bmax*H*A^3 := by positivity
  change realPairL1 (vectorSpatialRemainder n b u x) ≤ 5000*Bmax*H*A^3
  rw [vectorSpatialRemainder_apply]
  change |(spatialSecondRemainder n b _ _ x).1|+|(spatialSecondRemainder n b _ _ x).2| ≤ _
  ring_nf at ht hm hβ ⊢
  nlinarith only [ht,hm,hβ,hn]

/-- The actual two-step residual bound from concrete uniform initial
jets and literal coefficient geometry. No remainder-size hypothesis is
present. The envelope is in physical x, not remaining-time coordinates. -/
theorem vectorTwoStepRemainder_uniform_bound {n b t x ell B Bmax D C : ℝ} {F : ℝ → ℝ}
    (hell : 0 < ell) (hB : 0 < B) (hD : 0 < D) (hC : 0 ≤ C) (hBcap : Bmax ≤ 2)
    (hgeom : transportJetGeometry n b B Bmax D (Icc (x-2) (x+2)))
    (hF : ContDiff ℝ ∞ F)
    (hjets : ∀ i ≤ 3, ∀ z, |iteratedDeriv i F z| ≤ C/(ell^i*Real.sqrt ell)) :
    let u := vectorPacket n b (zeroExtendedTransportProfile n b F t)
    realPairL1 (vectorTwoStepRemainder n b u x) ≤
      10000000*Bmax*localPacketHeight ell B C*(localPacketRate ell B D)^3 := by
  let u := vectorPacket n b (zeroExtendedTransportProfile n b F t)
  let H := localPacketHeight ell B C
  let A := localPacketRate ell B D
  have hH : 0 ≤ H := by dsimp [H,localPacketHeight]; positivity
  have hA : 0 ≤ A := by dsimp [A,localPacketRate]; positivity
  have hsmall : transportJetGeometry n b B Bmax D (Icc (x-1) (x+1)) := by
    intro y hy
    apply hgeom y
    constructor <;> linarith [hy.1,hy.2]
  have hr y (hy : y ∈ Icc (x-1) (x+1)) :
      realPairL1 (vectorSpatialRemainder n b u y) ≤ 5000*Bmax*H*A^3 := by
    have hg : transportJetGeometry n b B Bmax D (Icc (y-1) (y+1)) := by
      intro z hz
      apply hgeom z
      constructor <;> linarith [hy.1,hy.2,hz.1,hz.2]
    exact spatial_packet_uniform_bound (t:=t) hell hB hD hC hg hF hjets
  have hFirst := first_operator_uniform_bound (t:=t) hell hB hD hC hsmall hF hjets
  have hSecond := second_operator_uniform_bound (t:=t) hell hB hD hC hsmall hF hjets
  have hbx := (hgeom x ⟨by linarith,by linarith⟩).1
  have hbm := (hgeom (x-1) ⟨by linarith,by linarith⟩).1
  have hCoint : vectorCoin n b u=u := vectorCoin_zeroExtended_packet_eq n b t F
  have hAss := vectorTwoStepRemainder_l1_assemble hbx hbm hCoint
    (hr (x-1) ⟨le_rfl,by linarith⟩)
    (hr x ⟨by linarith,by linarith⟩)
    (hr (x+1) ⟨by linarith,le_rfl⟩) hFirst hSecond
  have hBhi := (hgeom x ⟨by linarith,by linarith⟩).2.2.1
  have hBmax : 0 < Bmax := (beta_pos ((abs_nonneg b).trans_lt hbx) hbx).trans_le hBhi
  have hsq : Bmax^2 ≤ 2*Bmax := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hsq (show 0 ≤ H*A^3 by positivity)
  have hn : 0 ≤ Bmax*H*A^3 := by positivity
  change realPairL1 (vectorTwoStepRemainder n b u x) ≤ _
  ring_nf at hAss hm ⊢
  nlinarith only [hAss,hm,hn]

#print axioms first_operator_uniform_bound
#print axioms second_operator_uniform_bound
#print axioms spatial_packet_uniform_bound
#print axioms vectorTwoStepRemainder_uniform_bound
end
end AiMath.Quantum.Hamming
