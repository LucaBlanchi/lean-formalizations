module

public import AiMath.QuantumTailContinuity
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace AiMath.Quantum
open Set Filter Topology

theorem binomialRate_continuous : Continuous binomialRate := by
  have h₁ := Real.continuous_mul_log.comp (continuous_const.mul continuous_id : Continuous (fun p : ℝ => 2*p))
  have h₂ := Real.continuous_mul_log.comp (continuous_const.mul (continuous_const.sub continuous_id) :
    Continuous (fun p : ℝ => 2*(1-p)))
  convert (h₁.const_mul (1/2)).add (h₂.const_mul (1/2)) using 1
  ext p
  dsimp only [binomialRate,Function.comp_apply,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,id_eq]
  ring

@[simp] theorem binomialRate_half : binomialRate (1/2)=0 := by norm_num [binomialRate]
@[simp] theorem binomialRate_one : binomialRate 1=Real.log 2 := by norm_num [binomialRate]

theorem hasDerivAt_binomialRate {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    HasDerivAt binomialRate (Real.log (p/(1-p))) p := by
  have hpa : 2*p≠0 := by positivity
  have hpb : 2*(1-p)≠0 := by positivity
  have h₁ := (hasDerivAt_id p).mul (((hasDerivAt_id p).const_mul 2).log hpa)
  have h₂ := ((hasDerivAt_const p 1).sub (hasDerivAt_id p)).mul
    ((((hasDerivAt_const p 1).sub (hasDerivAt_id p)).const_mul 2).log hpb)
  have h := h₁.add h₂
  convert h using 1
  · ext t; rfl
  · simp only [id_eq,Pi.sub_apply] at ⊢
    rw [Real.log_div hp.ne' (by linarith : 1-p≠0),Real.log_mul (by norm_num : (2:ℝ)≠0) hp.ne',
      Real.log_mul (by norm_num : (2:ℝ)≠0) (by linarith : 1-p≠0)]
    field_simp [hp.ne',show 1-p≠0 by linarith]
    <;> ring

theorem binomialRate_strictMono : StrictMonoOn binomialRate (Icc (1/2) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) binomialRate_continuous.continuousOn
  intro p hp
  rw [interior_Icc] at hp
  rcases hp with ⟨hplo,hphi⟩
  rw [(hasDerivAt_binomialRate (by linarith : 0<p) hphi).deriv]
  apply Real.log_pos
  apply (lt_div_iff₀ (by linarith : 0<1-p)).mpr
  linarith

theorem binomialRate_inverse_exists {a : ℝ} (ha : 0≤a) (ha1 : a≤Real.log 2) :
    ∃ s ∈ Icc (1/2:ℝ) 1, binomialRate s=a := by
  have h := intermediate_value_Icc (by norm_num : (1/2:ℝ)≤1) binomialRate_continuous.continuousOn
  have he : a∈Icc (binomialRate (1/2)) (binomialRate 1) := by
    rw [binomialRate_half,binomialRate_one]
    exact ⟨ha,ha1⟩
  obtain ⟨s,hs,hsa⟩ := h he
  exact ⟨s,hs,hsa⟩

/-- The inverse on [0,log 2], extended by 1 above log 2 and by 1/2 below 0. -/
noncomputable def binomialRateInverse (a : ℝ) : ℝ :=
  if h : 0≤a ∧ a≤Real.log 2 then Classical.choose (binomialRate_inverse_exists h.1 h.2)
  else if Real.log 2<a then 1 else 1/2

theorem binomialRateInverse_spec {a : ℝ} (ha : 0≤a) (ha1 : a≤Real.log 2) :
    binomialRateInverse a∈Icc (1/2:ℝ) 1 ∧ binomialRate (binomialRateInverse a)=a := by
  simp only [binomialRateInverse,dif_pos (And.intro ha ha1)]
  exact Classical.choose_spec (binomialRate_inverse_exists ha ha1)

theorem binomialRateInverse_saturated {a : ℝ} (ha : Real.log 2≤a) :
    binomialRateInverse a=1 := by
  rcases eq_or_lt_of_le ha with he | he
  · subst a
    have hs := binomialRateInverse_spec (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) le_rfl
    apply binomialRate_strictMono.injOn hs.1 (by norm_num : (1:ℝ)∈Icc (1/2:ℝ) 1)
    simpa using hs.2
  · rw [binomialRateInverse,dif_neg (by intro h; linarith),if_pos he]

theorem binomialRateInverse_bounds {a : ℝ} (ha : 0≤a) :
    (1/2:ℝ)≤binomialRateInverse a ∧ binomialRateInverse a≤1 := by
  by_cases hh : a≤Real.log 2
  · exact (binomialRateInverse_spec ha hh).1
  · rw [binomialRateInverse_saturated (by linarith)]
    norm_num

theorem binomialRateInverse_half_lt {a : ℝ} (ha : 0<a) : 1/2<binomialRateInverse a := by
  by_cases hh : a≤Real.log 2
  · have hs := binomialRateInverse_spec ha.le hh
    have hb := hs.1.1
    by_contra hn
    have he : binomialRateInverse a=1/2 := le_antisymm (le_of_not_gt hn) hb
    rw [he,binomialRate_half] at hs
    linarith [hs.2]
  · rw [binomialRateInverse_saturated (by linarith)]
    norm_num

/-- Subcritical test slopes are exactly those below the saturated inverse. -/
theorem binomialRate_lt_iff_inverse {a s : ℝ} (ha : 0<a)
    (hs : 1/2<s) (hs1 : s<1) : binomialRate s<a ↔ s<binomialRateInverse a := by
  by_cases hh : a≤Real.log 2
  · have hr := binomialRateInverse_spec ha.le hh
    simpa only [hr.2] using binomialRate_strictMono.lt_iff_lt ⟨hs.le,hs1.le⟩ hr.1
  · rw [binomialRateInverse_saturated (by linarith)]
    have he := binomialRate_strictMono ⟨hs.le,hs1.le⟩ (by norm_num : (1:ℝ)∈Icc (1/2:ℝ) 1) hs1
    rw [binomialRate_one] at he
    exact iff_of_true (by linarith) hs1

theorem inverse_lt_iff_binomialRate {a s : ℝ} (ha : 0<a)
    (hs : 1/2<s) (hs1 : s<1) : binomialRateInverse a<s ↔ a<binomialRate s := by
  by_cases hh : a≤Real.log 2
  · have hr := binomialRateInverse_spec ha.le hh
    simpa only [hr.2] using (binomialRate_strictMono.lt_iff_lt hr.1 ⟨hs.le,hs1.le⟩).symm
  · rw [binomialRateInverse_saturated (by linarith)]
    have he := binomialRate_strictMono ⟨hs.le,hs1.le⟩ (by norm_num : (1:ℝ)∈Icc (1/2:ℝ) 1) hs1
    rw [binomialRate_one] at he
    exact iff_of_false (by linarith) (by linarith)

#print axioms binomialRate_strictMono
#print axioms binomialRate_lt_iff_inverse
end AiMath.Quantum
