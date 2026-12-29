module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.Probability.Martingale.Convergence

@[expose] public section
open MeasureTheory MeasurableSpace Set Filter
namespace SimplexRemoval

variable {Ω : Type*} {m : MeasurableSpace Ω}
variable {μ : Measure Ω} [IsFiniteMeasure μ] {r : MeasurableSpace Ω} {U T : Set Ω}

noncomputable def hit (T : Set Ω) : Ω → ℝ := T.indicator (fun _ => 1)

theorem hit_int (h : MeasurableSet[m] T) : Integrable (hit T) μ :=
  (integrable_const _).indicator h

theorem hit_nonneg (T : Set Ω) : 0 ≤ hit T := by
  intro x
  simp only [hit,indicator,Pi.zero_apply]
  split <;> norm_num

theorem hit_bound (T : Set Ω) : hit T ≤ fun _ => 1 := by
  intro x
  simp only [hit,indicator]
  split <;> norm_num

omit [IsFiniteMeasure μ] in
theorem hit_real (ht : MeasurableSet[m] T) : ∫ x in U, hit T x ∂μ = μ.real (U ∩ T) := by
  rw [hit,setIntegral_indicator ht]; simp

theorem hit_mul (T : Set Ω) (g : Ω → ℝ) : hit T * g = T.indicator g := by
  ext x
  by_cases h : x ∈ T <;> simp [hit,h]

omit [IsFiniteMeasure μ] in
theorem ce_nonneg (r : MeasurableSpace Ω) (T : Set Ω) :
    0 ≤ᵐ[μ] μ[hit T | r] := condExp_nonneg (Eventually.of_forall (hit_nonneg T))

theorem ce_le (hr : r ≤ m) (ht : MeasurableSet[m] T) :
    μ[hit T | r] ≤ᵐ[μ] fun _ => 1 := by
  have h := condExp_mono (m := r) (hit_int (μ := μ) ht) (integrable_const (1:ℝ))
    (Eventually.of_forall (hit_bound T))
  rwa [condExp_const hr] at h

theorem ce_mul_int {g : Ω → ℝ} (hr : r ≤ m) (ht : MeasurableSet[m] T)
    (hg : Integrable g μ) : Integrable (μ[hit T | r] * g) μ := by
  apply hg.bdd_mul (c := (1:ℝ)) integrable_condExp.aestronglyMeasurable
  filter_upwards [ce_nonneg (μ := μ) r T,ce_le (μ := μ) hr ht] with x hx hx'
  exact (Real.norm_of_nonneg hx).le.trans hx'

theorem pull {g f : Ω → ℝ} (hr : r ≤ m) (hu : MeasurableSet[r] U)
    (hg : StronglyMeasurable[r] g) (hf : Integrable f μ) (hgf : Integrable (g*f) μ) :
    ∫ x in U, g x * f x ∂μ = ∫ x in U, g x * μ[f | r] x ∂μ := by
  have h := condExp_mul_of_stronglyMeasurable_left hg hgf hf
  exact (setIntegral_condExp hr hgf hu).symm.trans (setIntegral_congr_ae (hr _ hu)
    (h.mono fun _ he _ => he))

theorem event_pull {g : Ω → ℝ} (hr : r ≤ m) (hu : MeasurableSet[r] U)
    (hg : StronglyMeasurable[r] g) (hgi : Integrable g μ) (ht : MeasurableSet[m] T) :
    ∫ x in U ∩ T, g x ∂μ = ∫ x in U, g x * μ[hit T | r] x ∂μ := by
  rw [← pull hr hu hg (hit_int ht) (by rw [mul_comm,hit_mul]; exact hgi.indicator ht)]
  change _ = ∫ x in U, (g * hit T) x ∂μ
  rw [mul_comm,hit_mul,setIntegral_indicator ht]

end SimplexRemoval
