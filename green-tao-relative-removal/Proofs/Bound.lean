module
public import Proofs.Independence
@[expose] public section
open MeasureTheory MeasurableSpace Set Filter
namespace SimplexRemoval
variable {Ω : Type*} {m R r F L A : MeasurableSpace Ω}
variable {μ : Measure[m] Ω} [IsFiniteMeasure μ]

noncomputable def good (μ : Measure[m] Ω) (r : MeasurableSpace Ω) (E : Set Ω) (η : ℝ) :=
  {x | μ[hit Eᶜ | r] x < η}

theorem measurable_good (μ : Measure[m] Ω) (r : MeasurableSpace Ω) (E : Set Ω) (η : ℝ) :
    MeasurableSet[r] (good μ r E η) :=
  measurableSet_lt stronglyMeasurable_condExp.measurable measurable_const

/-- Under relative independence the same error bound applies after any
additional test T on the remaining faces, provided that on D this test
forces a good value of the coarser conditional expectation. -/
theorem error_bound (hR : R ≤ m) (hr : r ≤ R) (hL : L ≤ r) (hF : F ≤ m)
    (rel : Relative μ F R L) (hA : r ≤ A) (ha : A ≤ r ⊔ F)
    {T D E : Set Ω} {η : ℝ} (ht : MeasurableSet[R] T) (hd : MeasurableSet[A] D)
    (he : MeasurableSet[r ⊔ F] E) (hgood : T ∩ D ⊆ good μ A E η) :
    μ.real (T ∩ D ∩ Eᶜ) ≤ η * μ.real (T ∩ D) := by
  let V := D ∩ good μ A E η
  have hv : MeasurableSet[A] V := hd.inter (measurable_good _ _ _ _)
  have heq : T ∩ D = V ∩ T := by unfold V; grind
  have heq' : T ∩ D ∩ Eᶜ = V ∩ Eᶜ ∩ T := by rw [heq]; ext; simp; tauto
  have hj : r ⊔ F ≤ m := sup_le (hr.trans hR) hF
  have hm := ha.trans hj
  have ht' := hR _ ht
  have he' := hj _ he.compl
  let g := μ[hit T | r]
  have hi : Integrable g μ := integrable_condExp
  have hg : StronglyMeasurable[A] g := stronglyMeasurable_condExp.mono hA
  have hi' : Integrable (g * μ[hit Eᶜ | A]) μ :=
    ce_mul_int (hr.trans hR) ht' integrable_condExp
  rw [heq',heq,← hit_real ht',← hit_real ht',
    ← transfer hR hr hL hF rel ht ((ha _ hv).inter he.compl),
    ← transfer hR hr hL hF rel ht (ha _ hv), event_pull hm hv hg hi he',
    ← integral_const_mul]
  refine integral_mono_ae hi'.integrableOn (hi.const_mul η).integrableOn ?_
  filter_upwards [ae_restrict_mem (hm _ hv),ae_restrict_of_ae (ce_nonneg (μ := μ) r T)] with x hx hx'
  rw [mul_comm η]
  exact mul_le_mul_of_nonneg_left (le_of_lt hx.2) hx'

end SimplexRemoval
