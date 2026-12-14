module

public import AiMath.QuantumHammingSupportMargin
public import AiMath.QuantumHammingConsistencyGap
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

set_option maxHeartbeats 600000
namespace AiMath.Quantum.Hamming
noncomputable section

/-- A uniform error envelope without division by the bias d. -/
def uniformErrorEnvelope (ell d δ : ℝ) : ℝ :=
  1/ell^3 + (d*Real.sqrt d/ell^3+Real.sqrt d/ell)/(δ*Real.sqrt δ) +
    1/(ell*δ) + 1/δ^2

def uniformErrorPotential (ell d δ : ℝ) : ℝ :=
  δ/ell^3 - 2*(d*Real.sqrt d/ell^3+Real.sqrt d/ell)/Real.sqrt δ +
    Real.log δ/ell - 1/δ

/-- A bias-uniform inverse-speed estimate for the actual radial coefficient.
It includes the balanced case without dividing by the bias. -/
theorem inverse_beta_le_gap_sqrt {n b x : ℝ} (hb : |b| < n-2*x) :
    1/beta n b x ≤ 1+Real.sqrt |b|/Real.sqrt (interiorGap n b x) := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hB := beta_pos hr hb
  have hδ := interiorGap_pos hb
  have hs := Real.sqrt_pos.2 hδ
  have hsq : (1/beta n b x)^2 ≤ 1+|b|/(2*interiorGap n b x) := by
    calc
      _ = 1/(beta n b x)^2 := by ring
      _ ≤ (n-2*x)/(2*interiorGap n b x) := by
        apply (div_le_div_iff₀ (sq_pos_of_pos hB) (by positivity)).2
        simpa only [one_mul] using radius_mul_beta_sq_ge_gap hr hb
      _ = _ := by
        field_simp [hδ.ne']
        dsimp [interiorGap]
        ring
  have hratio : (Real.sqrt |b|/Real.sqrt (interiorGap n b x))^2 =
      |b|/interiorGap n b x := by
    rw [div_pow,Real.sq_sqrt (abs_nonneg b),Real.sq_sqrt hδ.le]
  have hratnon : 0 ≤ Real.sqrt |b|/Real.sqrt (interiorGap n b x) := by positivity
  have hden : 0 ≤ |b|/(2*interiorGap n b x) := by positivity
  have hdouble : |b|/interiorGap n b x=2*(|b|/(2*interiorGap n b x)) := by ring
  have hv : 0 ≤ 1/beta n b x := by positivity
  nlinarith

/-- The source-shaped local error is dominated by a single envelope on all
strictly interior sites, including zero bias. Geometry and summation remain
separate from this actual-coefficient inequality. -/
theorem localError_le_uniformErrorEnvelope {n b x ell : ℝ}
    (hell : 0 < ell) (hb : |b| < n-2*x) :
    1/(ell*beta n b x)^3 + 1/(interiorGap n b x*ell*beta n b x) +
      1/(interiorGap n b x)^2 ≤
        4*uniformErrorEnvelope ell |b| (interiorGap n b x) := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hB := beta_pos hr hb
  have hδ := interiorGap_pos hb
  have hs := Real.sqrt_pos.2 hδ
  let u := Real.sqrt |b|/Real.sqrt (interiorGap n b x)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hi : 1/beta n b x ≤ 1+u := inverse_beta_le_gap_sqrt hb
  have hc : (1/beta n b x)^3 ≤ 4*(1+u^3) := by
    calc
      _ ≤ (1+u)^3 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (u-1)) (show 0 ≤ u+1 by positivity)]
  have hcscale := div_le_div_of_nonneg_right hc (show 0 ≤ ell^3 by positivity)
  have hiscale := div_le_div_of_nonneg_right hi
    (show 0 ≤ ell*interiorGap n b x by positivity)
  have hleft : 1/(ell*beta n b x)^3 = (1/beta n b x)^3/ell^3 := by ring
  have hmiddle : 1/(interiorGap n b x*ell*beta n b x) =
      (1/beta n b x)/(ell*interiorGap n b x) := by ring
  have hu3 : u^3 = |b| *Real.sqrt |b|/
      (interiorGap n b x*Real.sqrt (interiorGap n b x)) := by
    dsimp [u]
    have hd := Real.sq_sqrt (abs_nonneg b)
    have he := Real.sq_sqrt hδ.le
    field_simp [hs.ne']
    linear_combination
      (interiorGap n b x*Real.sqrt |b|)*hd - (Real.sqrt |b| *|b|)*he
  rw [hleft,hmiddle]
  have hδnon : 0 ≤ 1/(interiorGap n b x)^2 := by positivity
  have hconst : 0 ≤ 1/(ell*interiorGap n b x) := by positivity
  have huTerm : 0 ≤ u/(ell*interiorGap n b x) := by positivity
  have hfinal :
      4*(1+u^3)/ell^3+(1+u)/(ell*interiorGap n b x)+
          1/(interiorGap n b x)^2 ≤
        4*uniformErrorEnvelope ell |b| (interiorGap n b x) := by
    have hdiff : 4*uniformErrorEnvelope ell |b| (interiorGap n b x) -
        (4*(1+u^3)/ell^3+(1+u)/(ell*interiorGap n b x)+
          1/(interiorGap n b x)^2) =
        3*(Real.sqrt |b|/(ell*interiorGap n b x*Real.sqrt (interiorGap n b x))+
          1/(ell*interiorGap n b x)+1/(interiorGap n b x)^2) := by
      dsimp [uniformErrorEnvelope]
      rw [hu3]
      dsimp [u]
      field_simp [hell.ne',hδ.ne',hs.ne']
      ring
    have hpos : 0 ≤ 3*(Real.sqrt |b|/
        (ell*interiorGap n b x*Real.sqrt (interiorGap n b x))+
          1/(ell*interiorGap n b x)+1/(interiorGap n b x)^2) := by positivity
    linarith only [hdiff,hpos]
  exact (add_le_add (add_le_add hcscale hiscale) le_rfl).trans hfinal

/-- The antiderivative is valid also at d=0; only the clearance is positive. -/
theorem hasDerivAt_uniformErrorPotential {ell d δ : ℝ} (hell : 0<ell) (hδ : 0<δ) :
    HasDerivAt (uniformErrorPotential ell d) (uniformErrorEnvelope ell d δ) δ := by
  have hS := (hasDerivAt_id δ).sqrt hδ.ne'
  have hs := Real.sqrt_pos.2 hδ
  have h1 := (hasDerivAt_id δ).div_const (ell^3)
  have h2 := (hasDerivAt_const δ (2*(d*Real.sqrt d/ell^3+Real.sqrt d/ell))).div hS hs.ne'
  have h3 := (Real.hasDerivAt_log hδ.ne').div_const ell
  have h4 := (hasDerivAt_const δ (1:ℝ)).div (hasDerivAt_id δ) hδ.ne'
  have h := ((h1.sub h2).add h3).sub h4
  convert h using 1
  · rfl
  · dsimp [uniformErrorEnvelope]
    have he := Real.sq_sqrt hδ.le
    generalize Real.sqrt δ=s at *
    rw [← he]
    field_simp [hell.ne',hs.ne'] <;> ring

theorem uniformErrorEnvelope_pos {ell d δ : ℝ} (hell : 0<ell)
    (hd : 0≤d) (hδ : 0<δ) : 0 < uniformErrorEnvelope ell d δ := by
  unfold uniformErrorEnvelope
  positivity

theorem continuousAt_uniformErrorEnvelope {ell d δ : ℝ} (hell : 0<ell) (hδ : 0<δ) :
    ContinuousAt (uniformErrorEnvelope ell d) δ := by
  have hs := Real.sqrt_pos.2 hδ
  have h1 : ContinuousAt (fun x : ℝ =>
      (d*Real.sqrt d/ell^3+Real.sqrt d/ell)/(x*Real.sqrt x)) δ :=
    continuousAt_const.div (continuousAt_id.mul Real.continuous_sqrt.continuousAt)
      (mul_ne_zero hδ.ne' hs.ne')
  have h2 : ContinuousAt (fun x : ℝ => 1/(ell*x)) δ :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id) (mul_ne_zero hell.ne' hδ.ne')
  have h3 : ContinuousAt (fun x : ℝ => 1/x^2) δ :=
    continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hδ.ne')
  exact ((continuousAt_const.add h1).add h2).add h3

theorem integral_uniformErrorEnvelope {ell d a b : ℝ} (hell : 0<ell)
    (ha : 0<a) (hab : a≤b) :
    (∫ δ in a..b, uniformErrorEnvelope ell d δ) =
      uniformErrorPotential ell d b-uniformErrorPotential ell d a := by
  have hpos : ∀ x ∈ Set.uIcc a b, 0<x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact lt_of_lt_of_le ha hx.1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hasDerivAt_uniformErrorPotential hell (hpos x hx))
  apply ContinuousOn.intervalIntegrable
  intro x hx
  exact (continuousAt_uniformErrorEnvelope hell (hpos x hx)).continuousWithinAt

#print axioms hasDerivAt_uniformErrorPotential
#print axioms inverse_beta_le_gap_sqrt
#print axioms localError_le_uniformErrorEnvelope
#print axioms integral_uniformErrorEnvelope
end
end AiMath.Quantum.Hamming
