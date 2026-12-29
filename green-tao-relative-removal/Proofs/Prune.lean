module
public import Proofs.Approx
public import Proofs.Thin
@[expose] public section
open MeasureTheory MeasurableSpace Set Filter
namespace SimplexRemoval
variable {Ω I : Type*} {m R F L : MeasurableSpace Ω}
variable {μ ν : Measure[m] Ω} [IsFiniteMeasure μ]

def Positive (μ ν : Measure[m] Ω) (r : I → MeasurableSpace Ω) : Prop :=
  ∀ E : I → Set Ω, (∀ i, MeasurableSet[r i] (E i)) →
    0 < ν (⋂ i, E i) → 0 < μ (⋂ i, E i)

/-- Eliminate a single maximal face shared by any nonempty collection
of the events. The induction hypothesis uses the original measure ν. -/
theorem prune [Fintype I] {r old : I → MeasurableSpace Ω}
    (hR : R ≤ m) (hr : ∀ i, r i ≤ R) (hF : F ≤ m) (hl : L ≤ F)
    (rel : Relative μ F R L)
    (affected : I → Prop) (used : ∃ i, affected i)
    (shared : ∀ i, affected i → L ≤ r i ∧ old i ≤ r i ⊔ F ∧ LocalAC μ ν (r i ⊔ F))
    (rest : ∀ i, ¬affected i → old i ≤ r i)
    (ih : Positive μ ν r) : Positive μ ν old := by
  classical
  intro E he hq
  obtain ⟨s,hs,thinE⟩ := thin_family r F E affected
  obtain ⟨i₀,hi₀⟩ := used
  let η : ℝ := 1 / (Fintype.card I + 1 : ℝ)
  have hη : 0 < η := by unfold η; positivity
  have small : Fintype.card I * η < 1 := by
    unfold η; field_simp; linarith
  let V := fun n => (⋂ i, E i) ∩
    {x | ∀ i, affected i → x ∈ good μ (stage (r i) s n) (E i) η}
  have eventuallyV : ∀ᵐ x ∂ν, x ∈ ⋂ i, E i → ∀ᶠ n in atTop, x ∈ V n := by
    have H : ∀ᵐ x ∂ν, ∀ i, affected i → x ∈ E i →
        ∀ᶠ n in atTop, x ∈ good μ (stage (r i) s n) (E i) η := by
      refine ae_all_iff.mpr fun i => ?_
      by_cases h : affected i
      · obtain ⟨_,ho,hac⟩ := shared i h
        exact (eventually_good rfl (sup_le ((hr i).trans hR) (hs.trans hF))
          (hac.shrink (sup_le_sup_left hs _)) (thinE i h (ho _ (he i))) hη).mono
          fun _ ht _ => ht
      · exact Eventually.of_forall fun _ h' => (h h').elim
    filter_upwards [H] with x hx hx'
    have h : ∀ᶠ n in atTop, ∀ i, affected i → x ∈ good μ (stage (r i) s n) (E i) η := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : affected i
      · exact (hx i hi (mem_iInter.mp hx' i)).mono fun _ ht _ => ht
      · exact Eventually.of_forall fun _ h => (hi h).elim
    exact h.mono fun _ hn => ⟨hx',hn⟩
  have ac := (shared i₀ hi₀).2.2.shrink le_sup_right
  obtain ⟨n,b,hb⟩ := choose_atom hs hl hF ac hq eventuallyV
  let D := atom s n b
  have ht (i : I) : ∃ T : Set Ω, MeasurableSet[r i] T ∧
      ∀ x ∈ D, x ∈ good μ (stage (r i) s n) (E i) η ↔ x ∈ T :=
    atom_restrict b _ (measurable_good μ (stage (r i) s n) (E i) η)
  choose T hT eq using ht
  let U := fun i => if affected i then T i ∩ live μ L D else E i
  have hu (i) : MeasurableSet[r i] (U i) := by
    unfold U; split
    · next hi => exact (hT i).inter ((shared _ hi).1 _ (measurable_live _ _ _))
    · next hi => exact rest _ hi _ (he i)
  have sub : V n ∩ D ∩ live μ L D ⊆ ⋂ i, U i := by
    rintro x ⟨⟨⟨hx,hg⟩,hd⟩,hlive⟩
    apply mem_iInter.mpr
    intro i
    unfold U; split
    · next hi => exact ⟨(eq i _ hd).mp (hg i hi),hlive⟩
    · exact mem_iInter.mp hx i
  have hp := ih U hu (hb.trans_le (measure_mono sub))
  have hm : MeasurableSet[R] (⋂ i, U i) :=
    MeasurableSet.iInter fun i => hr i _ (hu i)
  have liveAll : (⋂ i, U i) ⊆ live μ L D := by
    intro x hx
    have hh := mem_iInter.mp hx i₀
    rw [show U i₀ = T i₀ ∩ live μ L D from ite_eq_left hi₀] at hh
    exact hh.2
  have pos := live_pos hR hF rel hm (hs _ (atom_F rfl n b)) hp liveAll
  apply intersect_pos E small pos
  intro i
  by_cases hi : affected i
  · obtain ⟨hl',ho,_⟩ := shared i hi
    apply error_bound hR (hr i) hl' hF rel le_sup_left ((stage_le rfl n).trans (sup_le_sup_left hs _))
      hm (atom_meas s n b (r i)) (ho _ (he i))
    rintro x ⟨hx,hD⟩
    have hh := mem_iInter.mp hx i
    rw [show U i = T i ∩ live μ L D from ite_eq_left hi] at hh
    exact (eq i _ hD).mpr hh.1
  · have hn : (⋂ j, U j) ∩ D ∩ (E i)ᶜ = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨⟨hx,_⟩,he⟩
      exact he (by simpa [U,hi] using mem_iInter.mp hx i)
    rw [hn,measureReal_empty]
    exact mul_nonneg hη.le pos.le

end SimplexRemoval
