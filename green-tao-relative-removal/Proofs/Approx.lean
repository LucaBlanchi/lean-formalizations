module
public import Proofs.Atoms
@[expose] public section
open MeasureTheory MeasurableSpace Set Filter Topology
namespace SimplexRemoval
variable {Ω : Type*} {m R r F L : MeasurableSpace Ω}
variable {μ ν : Measure[m] Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem LocalAC.shrink (h : LocalAC μ ν F) (hr : r ≤ F) : LocalAC μ ν r :=
  fun T ht => h T (hr _ ht)

omit [IsFiniteMeasure μ] in
theorem LocalAC.ae (h : LocalAC μ ν F) {p : Ω → Prop}
    (hm : MeasurableSet[F] {x | p x}) (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂ν, p x := by
  rw [ae_iff] at hp ⊢
  exact h _ hm.compl hp

theorem eventual_meas {s : ℕ → Set Ω} (hs : ∀ n, MeasurableSet[F] (s n)) :
    MeasurableSet[F] {x | ∀ᶠ n in atTop, x ∈ s n} := by
  have he : {x | ∀ᶠ n in atTop, x ∈ s n} = ⋃ n : ℕ, ⋂ j ≥ n, s j := by
    ext x; simp [eventually_atTop]
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => hs j

theorem eventually_good {s : ℕ → Set Ω} (hs : generateFrom (range s) = F)
    (hj : r ⊔ F ≤ m) (ac : LocalAC μ ν (r ⊔ F)) {E : Set Ω}
    (he : MeasurableSet[r ⊔ F] E) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ x ∂ν, x ∈ E → ∀ᶠ n in atTop, x ∈ good μ (stage r s n) E η := by
  let seq := fun n => good μ (stage r s n) E η
  have hm : MeasurableSet[r ⊔ F] {x | ∀ᶠ n in atTop, x ∈ seq n} :=
    eventual_meas (fun n => stage_le hs n _ (measurable_good _ _ _ _))
  apply ac.ae
  · have eq : {x | x ∈ E → ∀ᶠ n in atTop, x ∈ seq n} =
        Eᶜ ∪ {x | ∀ᶠ n in atTop, x ∈ seq n} := by ext; simp [imp_iff_not_or]
    rw [eq]
    exact he.compl.union hm
  let ℱ : Filtration ℕ m := ⟨stage r s,stage_mono _ _,fun n => (stage_le hs n).trans hj⟩
  have hme : StronglyMeasurable[⨆ n, ℱ n] (hit Eᶜ) := by
    change StronglyMeasurable[⨆ n, stage r s n] (hit Eᶜ)
    rw [stage_sup hs]
    exact (measurable_const.indicator he.compl).stronglyMeasurable
  filter_upwards [(hit_int (μ := μ) (hj _ he.compl)).tendsto_ae_condExp
    (ℱ := ℱ) hme] with x hx hxe
  exact (tendsto_order.mp hx).2 η (by simpa [hit,hxe] using hη)

theorem atom_F {s : ℕ → Set Ω} (hs : generateFrom (range s) = F)
    (n) (b : Fin n → Bool) : MeasurableSet[F] (atom s n b) := by
  have h : stage ⊥ s n ≤ F := by simpa using stage_le (r := ⊥) hs n
  exact h _ (atom_meas s n b ⊥)

theorem choose_atom {s : ℕ → Set Ω} (hs : generateFrom (range s) ≤ F)
    (hl : L ≤ F) (hf : F ≤ m) (ac : LocalAC μ ν F)
    {U : Set Ω} {V : ℕ → Set Ω} (hu : 0 < ν U)
    (hv : ∀ᵐ x ∂ν, x ∈ U → ∀ᶠ n in atTop, x ∈ V n) :
    ∃ n, ∃ b : Fin n → Bool,
      0 < ν (V n ∩ atom s n b ∩ live μ L (atom s n b)) := by
  by_contra! h
  have hz : ∀ᵐ x ∂ν, ∀ n, ∀ b : Fin n → Bool, x ∉ V n ∩ atom s n b ∩ live μ L (atom s n b) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun b => ?_
    rw [ae_iff]
    simp only [not_not,Set.ofPred_mem_eq]; exact le_bot_iff.mp (h n b)
  have he : ∀ᵐ x ∂ν, ∀ n, ∀ b : Fin n → Bool, x ∈ atom s n b → x ∈ live μ L (atom s n b) :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun b => live_ae hl hf ac (hs _ (atom_F rfl n b))
  have hn : ∀ᵐ x ∂ν, x ∉ U := by
    filter_upwards [hz,he,hv] with x hn he hv hx
    obtain ⟨n,hx'⟩ := (hv hx).exists
    obtain ⟨b,hb⟩ := atom_cover s n x
    exact hn n b ⟨⟨hx',hb⟩,he n b hb⟩
  rw [ae_iff] at hn
  exact hu.ne' (by simpa using hn)

end SimplexRemoval
