module

public import AiMath.QuantumHammingLocalErrorUniform
public import AiMath.QuantumHammingLocalErrorGeometry

@[expose] public section

namespace AiMath.Quantum.Hamming
open Set
noncomputable section

/-- The literal characteristic speed never exceeds one. -/
theorem remainingSpeed_le_one {d s : ℝ} (hs : 0 < s) : remainingSpeed d s ≤ 1 := by
  have hroot := Real.sqrt_nonneg (d^2+4*s^2)
  have hsquare := Real.sq_sqrt (by positivity : 0 ≤ d^2+4*s^2)
  have hrootpos := Real.sqrt_pos.2 (by positivity : 0 < d^2+4*s^2)
  have hlower : 2*s ≤ Real.sqrt (d^2+4*s^2) := by nlinarith [sq_nonneg d]
  unfold remainingSpeed
  exact (div_le_iff₀ hrootpos).2 (by simpa using hlower)

theorem transportJetGeometry_mono_set {n b B Bmax D : ℝ} {s t : Set ℝ}
    (h : transportJetGeometry n b B Bmax D t) (hst : s ⊆ t) :
    transportJetGeometry n b B Bmax D s := fun y hy => h y (hst hy)

/-- Concrete coefficient geometry on the physical packet band enlarged
by four x-sites. No remaining-time shift is substituted for that enlargement. -/
theorem remaining_band_transportJetGeometry {n b a s : ℝ}
    (ha : 0 < a) (has : a ≤ s) (hclear : 8 ≤ inverseRemainingTime |b| a) :
    transportJetGeometry n b (remainingSpeed |b| a/2) (2*remainingSpeed |b| s)
      (inverseRemainingTime |b| a/2)
      (Icc (((n-|b|)/2-inverseRemainingTime |b| s)-4)
        (((n-|b|)/2-inverseRemainingTime |b| a)+4)) := by
  let l := (n-|b|)/2-inverseRemainingTime |b| s
  let r := (n-|b|)/2-inverseRemainingTime |b| a
  have hs : 0 < s := ha.trans_le has
  have hδa := inverseRemainingTime_pos (abs_nonneg b) ha
  have hmono := inverseRemainingTime_mono (d:=|b|) ha.le has
  have hlr : l ≤ r := by dsimp [l,r]; linarith
  have hbase : ∀ z ∈ Icc l r,
      |b| < n-2*z ∧ remainingSpeed |b| a ≤ beta n b z ∧
        beta n b z ≤ remainingSpeed |b| s ∧ inverseRemainingTime |b| a ≤ interiorGap n b z := by
    intro z hz
    have hbz : |b| < n-2*z := by dsimp [r] at hz; linarith [hz.2]
    have hlo := remainingSpeed_le_beta ha hz.2
    have hhi := beta_antitone_interior hz.1 hbz
    rw [beta_inverseRemainingTime hs] at hhi
    have hgap : inverseRemainingTime |b| a ≤ interiorGap n b z := by
      dsimp [interiorGap,r] at *
      linarith [hz.2]
    exact ⟨hbz,hlo,hhi,hgap⟩
  have hneighbor : ∀ z ∈ Icc l r, ∀ y, |y-z| ≤ 4 →
      |b| < n-2*y ∧ remainingSpeed |b| a/2 ≤ beta n b y ∧
        beta n b y ≤ 2*remainingSpeed |b| s ∧ inverseRemainingTime |b| a/2 ≤ interiorGap n b y := by
    intro z hz y hy
    obtain ⟨hbz,hlo,hhi,hgap⟩ := hbase z hz
    have hn := neighbour_clearance_speed hbz (by norm_num : (0:ℝ) ≤ 4) hy
      (show 2*4 ≤ interiorGap n b z by linarith)
    exact ⟨hn.1,by linarith [hn.2.2.2.1],by linarith [hn.2.2.2.2],by linarith [hn.2.1]⟩
  intro y hy
  change l-4 ≤ y ∧ y ≤ r+4 at hy
  by_cases hyl : y < l
  · apply hneighbor l ⟨le_rfl,hlr⟩ y
    apply abs_le.mpr
    constructor <;> linarith [hy.1,hy.2]
  · by_cases hyr : r < y
    · apply hneighbor r ⟨hlr,le_rfl⟩ y
      apply abs_le.mpr
      constructor <;> linarith [hy.1,hy.2]
    · exact hneighbor y ⟨le_of_not_gt hyl,le_of_not_gt hyr⟩ y (by simp)

theorem remaining_band_parameters {b a s : ℝ} (ha : 0 < a) (has : a ≤ s)
    (hclear : 8 ≤ inverseRemainingTime |b| a) :
    0 < remainingSpeed |b| a/2 ∧
      1 ≤ inverseRemainingTime |b| a/2 ∧ 2*remainingSpeed |b| s ≤ 2 := by
  have hs : 0 < s := ha.trans_le has
  have hspeed := remainingSpeed_pos (d:=|b|) ha
  have hspeedmax := remainingSpeed_le_one (d:=|b|) hs
  exact ⟨by positivity,by linarith,by linarith⟩

#print axioms remaining_band_transportJetGeometry
#print axioms remaining_band_parameters
end
end AiMath.Quantum.Hamming
