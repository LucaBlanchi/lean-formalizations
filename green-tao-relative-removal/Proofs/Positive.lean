module
public import Proofs.Bound
@[expose] public section
open MeasureTheory MeasurableSpace Set Filter
namespace SimplexRemoval
variable {Ω : Type*} {m R F L : MeasurableSpace Ω}
variable {μ ν : Measure[m] Ω} [IsFiniteMeasure μ]

/-- Absolute continuity on individual faces suffices in the limit. -/
def LocalAC (μ ν : Measure[m] Ω) (r : MeasurableSpace Ω) : Prop :=
  ∀ T, MeasurableSet[r] T → μ T = 0 → ν T = 0

def live (μ : Measure[m] Ω) (L : MeasurableSpace Ω) (D : Set Ω) :=
  {x | 0 < μ[hit D | L] x}

theorem measurable_live (μ : Measure[m] Ω) (L : MeasurableSpace Ω) (D : Set Ω) :
    MeasurableSet[L] (live μ L D) :=
  measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable

theorem live_ae (hl : L ≤ F) (hf : F ≤ m) (ac : LocalAC μ ν F)
    {D : Set Ω} (hd : MeasurableSet[F] D) :
    ∀ᵐ x ∂ν, x ∈ D → x ∈ live μ L D := by
  let U := (live μ L D)ᶜ
  have hu : MeasurableSet[L] U := (measurable_live _ _ _).compl
  have z : μ (U ∩ D) = 0 := by
    rw [← measureReal_eq_zero_iff,← hit_real (hf _ hd),
      ← setIntegral_condExp (hl.trans hf) (hit_int (hf _ hd)) hu]
    refine le_antisymm (integral_nonpos_of_ae ?_) (integral_nonneg_of_ae ?_)
    · filter_upwards [ae_restrict_mem ((hl.trans hf) _ hu)] with x hx
      exact not_lt.mp hx
    · exact ae_restrict_of_ae (ce_nonneg _ _)
  have he := ac _ (MeasurableSet.inter (hl _ hu) hd) z
  rw [ae_iff]
  exact measure_mono_null (by intro x hx; simp at hx; exact ⟨hx.2,hx.1⟩) he

theorem live_pos (hR : R ≤ m) (hf : F ≤ m)
    (rel : Relative μ F R L) {T D : Set Ω} (ht : MeasurableSet[R] T) (hd : MeasurableSet[F] D)
    (hpos : 0 < μ T) (h : T ⊆ live μ L D) :
    0 < μ.real (T ∩ D) := by
  rw [← hit_real (hf _ hd),← setIntegral_condExp hR (hit_int (hf _ hd)) ht,
    integral_congr_ae (ae_restrict_of_ae (s := T) (rel D hd)),
    setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae (ce_nonneg _ _))
      integrable_condExp.integrableOn]
  exact hpos.trans_le (measure_mono fun x hx => ⟨(h hx).ne',hx⟩)

theorem intersect_pos {I : Type*} [Fintype I] (E : I → Set Ω) {T : Set Ω}
    {η : ℝ} (he : Fintype.card I * η < 1) (ht : 0 < μ.real T)
    (h : ∀ i, μ.real (T ∩ (E i)ᶜ) ≤ η * μ.real T) : 0 < μ (⋂ i, E i) := by
  by_contra! hz
  have hz' : μ.real (⋂ i, E i) = 0 := by
    rw [measureReal_eq_zero_iff]; exact le_bot_iff.mp hz
  have cov : T ⊆ (⋂ i, E i) ∪ ⋃ i, T ∩ (E i)ᶜ := by
    intro x hx
    by_cases h : ∀ i, x ∈ E i
    · exact .inl (mem_iInter.mpr h)
    · obtain ⟨i,hi⟩ := not_forall.mp h
      exact .inr (mem_iUnion.mpr ⟨i,hx,hi⟩)
  have hb := (measureReal_mono (μ := μ) cov).trans (measureReal_union_le _ _)
  rw [hz', zero_add] at hb
  have hc := (hb.trans (measureReal_iUnion_fintype_le _)).trans
    (Finset.sum_le_sum (fun i _ => h i))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc] at hc
  exact (mul_lt_of_lt_one_left ht he).not_ge hc

end SimplexRemoval
