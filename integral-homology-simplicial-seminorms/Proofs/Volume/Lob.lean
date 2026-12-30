module
public import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

/-- The π-periodic Lobachevsky function. -/
def lob (x : ℝ) : ℝ := -(∫ t in (0:ℝ)..x, log (sin t)) - x * log 2

lemma lob_cont : Continuous lob :=
  (intervalIntegral.continuous_primitive (fun _ _ => intervalIntegrable_log_sin) 0).neg.sub
    (continuous_id.mul continuous_const)

@[simp] lemma lob_zero : lob 0 = 0 := by simp [lob]
@[simp] lemma lob_pi : lob π = 0 := by rw [lob,integral_log_sin_zero_pi];ring
@[simp] lemma lob_half : lob (π/2) = 0 := by rw [lob,integral_log_sin_zero_pi_div_two];ring

@[simp] lemma lob_neg (x : ℝ) : lob (-x) = -lob x := by
  have h := intervalIntegral.integral_comp_neg (a:=0) (b:=x) (log ∘ sin)
  simp only [comp_apply,sin_neg,log_neg_eq_log,neg_zero] at h
  rw [intervalIntegral.integral_symm (b:=-x)] at h
  rw [lob,lob,h];ring

lemma lob_period (x : ℝ) : lob (x+π) = lob x := by
  have h := intervalIntegral.integral_comp_add_left (a:=0) (b:=x) (log ∘ sin) π
  simp only [comp_apply,show ∀ x, sin (π+x) = -sin x by intro y;rw [add_comm,sin_add_pi],log_neg_eq_log,add_zero] at h
  have t := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_log_sin (a:=0) (b:=π)) (intervalIntegrable_log_sin (b:=π+x))
  simp only [comp_apply] at t
  rw [integral_log_sin_zero_pi,← h] at t
  rw [lob,lob,add_comm x,← t];ring

lemma lob_d {x : ℝ} (hx : sin x ≠ 0) : HasDerivAt lob (-log (sin x)-log 2) x := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_log_sin (a:=0) (b:=x))
    ((measurable_log.comp continuous_sin.measurable).stronglyMeasurable.stronglyMeasurableAtFilter)
    (continuous_sin.continuousAt.log hx)
  have e := h.neg.sub ((hasDerivAt_id' x).mul_const (log 2))
  rw [one_mul] at e
  exact e

def angle (z : ℂ) := lob z.arg

lemma angle_real {z : ℂ} (h : z.im = 0) : angle z = 0 := by
  unfold angle
  rcases le_or_gt 0 z.re with hz | hz
  · rw [Complex.arg_eq_zero_iff.mpr ⟨hz,h⟩,lob_zero]
  · rw [Complex.arg_eq_pi_iff.mpr ⟨hz,h⟩,lob_pi]

@[simp] lemma angle_neg (z : ℂ) : angle (-z) = angle z := by
  rcases lt_trichotomy z.im 0 with hz|hz|hz
  · rw [angle,angle,Complex.arg_neg_eq_arg_add_pi_of_im_neg hz,lob_period]
  · rw [angle_real hz,angle_real (by simp [hz])]
  · rw [angle,angle,Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz,← lob_period (z.arg-π),sub_add_cancel]

@[simp] lemma angle_inv (z : ℂ) : angle z⁻¹ = -angle z := by
  simp only [angle,Complex.arg_inv]
  split <;> simp_all only [lob_neg,lob_pi,neg_zero]

lemma angle_cont {z : ℂ} (h : z ≠ 0) : ContinuousAt angle z := by
  have e : z ∈ Complex.slitPlane ∨ -z ∈ Complex.slitPlane := by
    by_cases hz : z.im = 0
    · have r : z.re ≠ 0 := fun p => h (Complex.ext p hz)
      simp [Complex.slitPlane,hz]; exact r.symm
    exact Or.inl (Or.inr hz)
  rcases e with e|e
  · exact lob_cont.continuousAt.comp (Complex.continuousAt_arg e)
  simpa [angle_neg,Function.comp_def] using
    (show ContinuousAt (fun x : ℂ => angle (-x)) z from
      (lob_cont.continuousAt.comp (Complex.continuousAt_arg e)).comp continuousAt_id.neg)

lemma angle_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |angle z| ≤ C := by
  obtain ⟨C,h⟩ := (isCompact_Icc (a:=-π) (b:=π)).exists_bound_of_continuousOn lob_cont.continuousOn
  exact ⟨|C|,abs_nonneg _,fun z => (h _ (Set.Ioc_subset_Icc_self (Complex.arg_mem_Ioc z))).trans
    (le_abs_self _)⟩

end ZeroSeminorm.Vol
