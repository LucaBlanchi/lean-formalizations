module

public import AiMath.QuantumHammingLocalErrorOperatorJets

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section
open scoped ContDiff

/-- Only local smoothness in the physical interior is asserted. The
operator estimates use derivatives through order three, although the
actual compact packet is smooth to every finite order. -/
theorem packetUp_contDiffAt {n b x : ℝ} {f : ℝ → ℝ}
    (hb : |b| < n-2*x) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (packetUp n b f) x := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  exact ((contDiffAt_chiUp hr hb).of_le le_top).mul hf

theorem packetDown_contDiffAt {n b x : ℝ} {f : ℝ → ℝ}
    (hb : |b| < n-2*x) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (packetDown n b f) x := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  exact ((contDiffAt_chiDown hr hb).of_le le_top).mul hf

theorem operator_fields_contDiffAt {n b x : ℝ} {f : ℝ → ℝ}
    (hb : |b| < n-2*x) (hf : ContDiffAt ℝ ∞ f x) :
    let u := vectorPacket n b f
    ContDiffAt ℝ 2 (fun y => beta n b y*(vectorFirst n b u y).1) x ∧
      ContDiffAt ℝ 2 (fun y => (vectorFirst n b u y).2) x ∧
      ContDiffAt ℝ 1 (fun y => beta n b y*(vectorSecond n b u y).1) x ∧
      ContDiffAt ℝ 1 (fun y => (vectorSecond n b u y).2) x := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hB : ContDiffAt ℝ ∞ (beta n b) x := (contDiffAt_beta hr hb).of_le le_top
  have hM : ContDiffAt ℝ ∞ (mu n b) x := (contDiffAt_mu hr.ne').of_le le_top
  have hM1 : ContDiffAt ℝ ∞ (deriv (mu n b)) x := hM.derivWithin (by simp)
  have hM2 : ContDiffAt ℝ ∞ (deriv (deriv (mu n b))) x := hM1.derivWithin (by simp)
  have hU := packetUp_contDiffAt hb hf
  have hD := packetDown_contDiffAt hb hf
  have hD1 : ContDiffAt ℝ ∞ (deriv (packetDown n b f)) x := hD.derivWithin (by simp)
  have hD2 : ContDiffAt ℝ ∞ (deriv (deriv (packetDown n b f))) x := hD1.derivWithin (by simp)
  have hBU : ContDiffAt ℝ ∞ (fun y => beta n b y*packetUp n b f y) x := hB.mul hU
  have hBU1 : ContDiffAt ℝ ∞ (deriv (fun y => beta n b y*packetUp n b f y)) x := hBU.derivWithin (by simp)
  have hBU2 : ContDiffAt ℝ ∞ (deriv (deriv (fun y => beta n b y*packetUp n b f y))) x := hBU1.derivWithin (by simp)
  have hVup := hBU1.neg.sub (hM1.mul hD)
  have hVdown := hB.neg.mul hD1
  have hWup := (hBU2.add (hM2.mul hD)).div_const 2
  have hWdown := (hB.neg.mul hD2).div_const 2
  exact ⟨(hB.mul hVup).of_le (by simp),hVdown.of_le (by simp),
    (hB.mul hWup).of_le (by simp),hWdown.of_le (by simp)⟩

#print axioms operator_fields_contDiffAt
end
end AiMath.Quantum.Hamming
