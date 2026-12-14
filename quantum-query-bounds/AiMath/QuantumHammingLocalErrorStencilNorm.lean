module

public import AiMath.QuantumHammingLocalErrorLowerNorm
public import AiMath.QuantumHammingConsistencyTwoStep

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

def realPairL1 (v : ℝ × ℝ) : ℝ := |v.1|+|v.2|

private theorem pairL1_add (v w : ℝ × ℝ) :
    realPairL1 (v+w) ≤ realPairL1 v+realPairL1 w := by
  have h1 := abs_add_le v.1 w.1
  have h2 := abs_add_le v.2 w.2
  dsimp [realPairL1]
  linarith

private theorem pairL1_four (u v w z : ℝ × ℝ) :
    realPairL1 (u+v+w+z) ≤ realPairL1 u+realPairL1 v+realPairL1 w+realPairL1 z := by
  have h1 := pairL1_add u v
  have h2 := pairL1_add (u+v) w
  have h3 := pairL1_add (u+v+w) z
  linarith

/-- A direct local stencil bound replaces any need to assume a global
isometry for the raw real stencil. Only actual interior coefficients at
its two coin sites are used. -/
theorem radialStride_l1_le_three {n b x M : ℝ} {v : ℝ → ℝ × ℝ}
    (hb : |b| < n-2*x) (hbm : |b| < n-2*(x-1))
    (hm : realPairL1 (v (x-1)) ≤ M) (h0 : realPairL1 (v x) ≤ M)
    (hp : realPairL1 (v (x+1)) ≤ M) :
    realPairL1 (radialStride n b 1 v x) ≤ 3*M := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hrm : 0 < n-2*(x-1) := (abs_nonneg b).trans_lt hbm
  have hB := beta_pos hr hb
  have hBm := beta_pos hrm hbm
  have hB1 := beta_le_one hr hb
  have hBm1 := beta_le_one hrm hbm
  have hMu := (mu_abs_lt_one hr hb).le
  have hMum := (mu_abs_lt_one hrm hbm).le
  have hT1 := abs_add_le (beta n b (x-1)*(v (x-1)).1) (mu n b (x-1)*(v x).2)
  have hT2 := abs_sub (mu n b x*(v x).1) (beta n b x*(v (x+1)).2)
  simp only [abs_mul,abs_of_pos hB,abs_of_pos hBm] at hT1 hT2
  have hc1 := mul_le_mul_of_nonneg_right hBm1 (abs_nonneg (v (x-1)).1)
  have hc2 := mul_le_mul_of_nonneg_right hMum (abs_nonneg (v x).2)
  have hc3 := mul_le_mul_of_nonneg_right hMu (abs_nonneg (v x).1)
  have hc4 := mul_le_mul_of_nonneg_right hB1 (abs_nonneg (v (x+1)).2)
  dsimp [realPairL1] at hm h0 hp ⊢
  dsimp [radialStride]
  have hxm : x-1=x-(1:ℝ) := rfl
  have hxp : x+1=x+(1:ℝ) := rfl
  nlinarith only [hT1,hT2,hc1,hc2,hc3,hc4,hm,h0,hp,
    abs_nonneg (v (x-1)).2,abs_nonneg (v (x+1)).1]

/-- Exact remainder assembly with a coarse but rigorous local norm
constant. Its three component estimates are supplied by the actual Taylor
bounds; the final actual-packet theorem discharges them separately. -/
theorem vectorTwoStepRemainder_l1_assemble {n b x M2 M1 M0 : ℝ} {u : ℝ → ℝ × ℝ}
    (hb : |b| < n-2*x) (hbm : |b| < n-2*(x-1)) (hC : vectorCoin n b u=u)
    (hRm : realPairL1 (vectorSpatialRemainder n b u (x-1)) ≤ M2)
    (hR : realPairL1 (vectorSpatialRemainder n b u x) ≤ M2)
    (hRp : realPairL1 (vectorSpatialRemainder n b u (x+1)) ≤ M2)
    (hFirst : realPairL1 (spatialFirstRemainder n b
      (fun y => (vectorFirst n b u y).1) (fun y => (vectorFirst n b u y).2) x) ≤ M1)
    (hSecond : realPairL1 (spatialZeroRemainder n b
      (fun y => (vectorSecond n b u y).1) (fun y => (vectorSecond n b u y).2) x) ≤ M0) :
    realPairL1 (vectorTwoStepRemainder n b u x) ≤ 4*M2+M1+M0 := by
  have hV := radialStride_l1_le_three hb hbm hRm hR hRp
  have heq : vectorTwoStepRemainder n b u x=
      radialStride n b 1 (vectorSpatialRemainder n b u) x+
        vectorSpatialRemainder n b u x+
        spatialFirstRemainder n b (fun y => (vectorFirst n b u y).1)
          (fun y => (vectorFirst n b u y).2) x+
        spatialZeroRemainder n b (fun y => (vectorSecond n b u y).1)
          (fun y => (vectorSecond n b u y).2) x := by
    unfold vectorTwoStepRemainder
    rw [hC]
    rfl
  rw [heq]
  have htri := pairL1_four
    (radialStride n b 1 (vectorSpatialRemainder n b u) x)
    (vectorSpatialRemainder n b u x)
    (spatialFirstRemainder n b (fun y => (vectorFirst n b u y).1)
      (fun y => (vectorFirst n b u y).2) x)
    (spatialZeroRemainder n b (fun y => (vectorSecond n b u y).1)
      (fun y => (vectorSecond n b u y).2) x)
  linarith only [hV,hR,hFirst,hSecond,htri]

#print axioms radialStride_l1_le_three
#print axioms vectorTwoStepRemainder_l1_assemble
end
end AiMath.Quantum.Hamming
