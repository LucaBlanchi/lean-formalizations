module

public import AiMath.QuantumHammingLocalErrorJetInstances
public import AiMath.QuantumHammingConsistencyTwoStep

@[expose] public section

set_option maxHeartbeats 1000000
namespace AiMath.Quantum.Hamming
noncomputable section
open scoped ContDiff

/-- Actual D1/D2 fields at the orders used by Taylor's theorem. The
finite-jet hypotheses on the packet are discharged by the zero-cut
transport wrapper below; they are not remainder or algorithm-error bounds. -/
theorem operator_packet_scalarJetBounds {n b x B H A : ℝ} {f : ℝ → ℝ}
    (hb : |b| < n-2*x) (hf : ContDiffAt ℝ 3 f x) (hA : 0 ≤ A)
    (hgap : 1/interiorGap n b x ≤ A) (hBhi : beta n b x ≤ B)
    (hup : scalarJetBound 3 (packetUp n b f) x (100*H) A)
    (hdown : scalarJetBound 3 (packetDown n b f) x (100*H) A) :
    let u := vectorPacket n b f
    scalarJetBound 2 (fun y => beta n b y*(vectorFirst n b u y).1) x (3686400*B^2*H*A) A ∧
      scalarJetBound 2 (fun y => (vectorFirst n b u y).2) x (12800*B*H*A) A ∧
      scalarJetBound 1 (fun y => beta n b y*(vectorSecond n b u y).1) x (870400*B^2*H*A^2) A ∧
      scalarJetBound 1 (fun y => (vectorSecond n b u y).2) x (3200*B*H*A^2) A := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hBc : ContDiffAt ℝ 3 (beta n b) x := (contDiffAt_beta hr hb).of_le le_top
  have hMc : ContDiffAt ℝ 3 (mu n b) x := (contDiffAt_mu hr.ne').of_le le_top
  have hUc : ContDiffAt ℝ 3 (packetUp n b f) x :=
    ((contDiffAt_chiUp hr hb).of_le le_top).mul hf
  have hDc : ContDiffAt ℝ 3 (packetDown n b f) x :=
    ((contDiffAt_chiDown hr hb).of_le le_top).mul hf
  have hM1c : ContDiffAt ℝ 2 (deriv (mu n b)) x := hMc.derivWithin (by norm_num)
  have hM2c : ContDiffAt ℝ 1 (deriv (deriv (mu n b))) x := hM1c.derivWithin (by norm_num)
  obtain ⟨hBj,hM1j,hM2j⟩ := actual_coefficient_scalarJetBounds hb hA hgap hBhi
  let βu : ℝ → ℝ := fun y => beta n b y*packetUp n b f y
  have hβuc : ContDiffAt ℝ 3 βu x := hBc.mul hUc
  have hβuj : scalarJetBound 3 βu x (25600*B*H) A := by
    have h := scalarJetBound.mul hBc hUc hBj hup hA
    convert h using 1 <;> norm_num <;> ring
  have hUd1c : ContDiffAt ℝ 2 (deriv βu) x := hβuc.derivWithin (by norm_num)
  have hUd1j : scalarJetBound 2 (deriv βu) x (25600*B*H*A) A := by
    convert hβuj.deriv using 1 <;> ring
  have hMdUc : ContDiffAt ℝ 2 (fun y => deriv (mu n b) y*packetDown n b f y) x :=
    hM1c.mul (hDc.of_le (by norm_num))
  have hMdUj : scalarJetBound 2 (fun y => deriv (mu n b) y*packetDown n b f y) x (3200*B*H*A) A := by
    have h := scalarJetBound.mul hM1c (hDc.of_le (by norm_num))
      hM1j (hdown.order_mono (by norm_num)) hA
    convert h using 1 <;> norm_num <;> ring
  let vup : ℝ → ℝ := fun y => -deriv βu y-deriv (mu n b) y*packetDown n b f y
  have hVuc : ContDiffAt ℝ 2 vup x := hUd1c.neg.sub hMdUc
  have hVuj : scalarJetBound 2 vup x (28800*B*H*A) A := by
    have h := scalarJetBound.sub hUd1c.neg hMdUc hUd1j.neg hMdUj
    convert h using 1 <;> ring
  have hDVc : ContDiffAt ℝ 2 (deriv (packetDown n b f)) x := hDc.derivWithin (by norm_num)
  have hDVj : scalarJetBound 2 (deriv (packetDown n b f)) x (100*H*A) A := by
    convert hdown.deriv using 1 <;> ring
  let vdown : ℝ → ℝ := fun y => -beta n b y*deriv (packetDown n b f) y
  have hVDc : ContDiffAt ℝ 2 vdown x := (hBc.of_le (by norm_num)).neg.mul hDVc
  have hVDj : scalarJetBound 2 vdown x (12800*B*H*A) A := by
    have h := scalarJetBound.mul (hBc.of_le (by norm_num)).neg hDVc
      (hBj.order_mono (by norm_num)).neg hDVj hA
    convert h using 1 <;> norm_num <;> ring
  have hBVj : scalarJetBound 2 (fun y => beta n b y*vup y) x (3686400*B^2*H*A) A := by
    have h := scalarJetBound.mul (hBc.of_le (by norm_num)) hVuc
      (hBj.order_mono (by norm_num)) hVuj hA
    convert h using 1 <;> norm_num <;> ring
  have hUd2c : ContDiffAt ℝ 1 (deriv (deriv βu)) x := hUd1c.derivWithin (by norm_num)
  have hUd2j : scalarJetBound 1 (deriv (deriv βu)) x (25600*B*H*A^2) A := by
    convert hUd1j.deriv using 1 <;> ring
  have hM2Dc : ContDiffAt ℝ 1 (fun y => deriv (deriv (mu n b)) y*packetDown n b f y) x :=
    hM2c.mul (hDc.of_le (by norm_num))
  have hM2Dj : scalarJetBound 1 (fun y => deriv (deriv (mu n b)) y*packetDown n b f y) x (1600*B*H*A^2) A := by
    have h := scalarJetBound.mul hM2c (hDc.of_le (by norm_num))
      hM2j (hdown.order_mono (by norm_num)) hA
    convert h using 1 <;> norm_num <;> ring
  let wup : ℝ → ℝ := fun y => (deriv (deriv βu) y+deriv (deriv (mu n b)) y*packetDown n b f y)/2
  have hWuc : ContDiffAt ℝ 1 wup x := (hUd2c.add hM2Dc).div_const 2
  have hWuj : scalarJetBound 1 wup x (13600*B*H*A^2) A := by
    have h := (scalarJetBound.add hUd2c hM2Dc hUd2j hM2Dj).const_mul (1/2:ℝ)
    convert h using 1
    · funext y
      dsimp [wup]
      ring
    · norm_num <;> ring
  have hDDc : ContDiffAt ℝ 1 (deriv (deriv (packetDown n b f))) x := hDVc.derivWithin (by norm_num)
  have hDDj : scalarJetBound 1 (deriv (deriv (packetDown n b f))) x (100*H*A^2) A := by
    convert hDVj.deriv using 1 <;> ring
  let wdown : ℝ → ℝ := fun y => -beta n b y*deriv (deriv (packetDown n b f)) y/2
  have hWDj : scalarJetBound 1 wdown x (3200*B*H*A^2) A := by
    have h := (scalarJetBound.mul (hBc.of_le (by norm_num)) hDDc
      (hBj.order_mono (by norm_num)) hDDj hA).const_mul (-1/2:ℝ)
    convert h using 1
    · funext y
      dsimp [wdown]
      ring
    · norm_num <;> ring
  have hBWj : scalarJetBound 1 (fun y => beta n b y*wup y) x (870400*B^2*H*A^2) A := by
    have h := scalarJetBound.mul (hBc.of_le (by norm_num)) hWuc
      (hBj.order_mono (by norm_num)) hWuj hA
    convert h using 1 <;> norm_num <;> ring
  exact ⟨hBVj,hVDj,hBWj,hWDj⟩

/-- All operator-jet inputs are now actual initial-profile and geometric
data. In particular no bounds on D1u or D2u are hypotheses. -/
theorem zeroExtended_operator_scalarJetBounds {n b t x ell B Bmax D C : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x) (hell : 0 < ell) (hB : 0 < B) (hD : 0 < D) (hC : 0 ≤ C)
    (hBlo : B ≤ beta n b x) (hBhi : beta n b x ≤ Bmax) (hDlo : D ≤ interiorGap n b x)
    (hF : ContDiff ℝ ∞ F)
    (hjets : ∀ i ≤ 3, ∀ z, |iteratedDeriv i F z| ≤ C/(ell^i*Real.sqrt ell)) :
    let u := vectorPacket n b (zeroExtendedTransportProfile n b F t)
    let H := localPacketHeight ell B C
    let A := localPacketRate ell B D
    scalarJetBound 2 (fun y => beta n b y*(vectorFirst n b u y).1) x (3686400*Bmax^2*H*A) A ∧
      scalarJetBound 2 (fun y => (vectorFirst n b u y).2) x (12800*Bmax*H*A) A ∧
      scalarJetBound 1 (fun y => beta n b y*(vectorSecond n b u y).1) x (870400*Bmax^2*H*A^2) A ∧
      scalarJetBound 1 (fun y => (vectorSecond n b u y).2) x (3200*Bmax*H*A^2) A := by
  have he := zeroExtendedTransportProfile_eventuallyEq (F:=F) (t:=t) hb
  have hf : ContDiffAt ℝ 3 (zeroExtendedTransportProfile n b F t) x :=
    ((contDiffAt_transportProfile hb hF).of_le (by simp)).congr_of_eventuallyEq he
  have hP := zeroExtended_packet_scalarJetBounds (t:=t) hb hell hB hD hC hBlo hDlo hF hjets
  have hA : 0 ≤ localPacketRate ell B D := by unfold localPacketRate; positivity
  have hgap : 1/interiorGap n b x ≤ localPacketRate ell B D := by
    have hi := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) hD hDlo
    have hn : 0 ≤ 1/(ell*B) := by positivity
    unfold localPacketRate
    linarith
  exact operator_packet_scalarJetBounds hb hf hA hgap hBhi hP.1 hP.2

#print axioms operator_packet_scalarJetBounds
#print axioms zeroExtended_operator_scalarJetBounds
end
end AiMath.Quantum.Hamming
