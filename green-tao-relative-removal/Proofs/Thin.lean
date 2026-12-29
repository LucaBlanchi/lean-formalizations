module
public import Proofs.Atoms
@[expose] public section
open MeasureTheory MeasurableSpace Set Filter
namespace SimplexRemoval
variable {Ω I : Type*} {r F : MeasurableSpace Ω}

@[instance_reducible] def thin (r F : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' E := ∃ S : Set (Set Ω), S.Countable ∧ generateFrom S ≤ F ∧ MeasurableSet[r ⊔ generateFrom S] E
  measurableSet_empty := ⟨∅,countable_empty,generateFrom_le (by simp),@MeasurableSet.empty Ω (r ⊔ generateFrom ∅)⟩
  measurableSet_compl := by
    rintro _ ⟨s,c,l,h⟩
    exact ⟨s,c,l,h.compl⟩
  measurableSet_iUnion := by
    intro f h
    choose S c l e using h
    refine ⟨⋃ n, S n,countable_iUnion c,generateFrom_le ?_,MeasurableSet.iUnion fun n =>
      (sup_le_sup_left (generateFrom_mono (subset_iUnion S n)) r) _ (e n)⟩
    intro A m
    obtain ⟨n,k⟩ := mem_iUnion.mp m
    exact l n _ (measurableSet_generateFrom k)

theorem thin_le : r ⊔ F ≤ thin r F := by
  apply sup_le
  · intro E h
    exact ⟨∅,countable_empty,generateFrom_le (by simp),(le_sup_left : r ≤ r ⊔ generateFrom ∅) _ h⟩
  intro E h
  exact ⟨{E},countable_singleton _,generateFrom_le (by simpa),
    (le_sup_right : generateFrom {E} ≤ r ⊔ generateFrom {E}) _ (measurableSet_generateFrom rfl)⟩

theorem thin_family [Countable I] (r : I → MeasurableSpace Ω)
    (F : MeasurableSpace Ω) (E : I → Set Ω) (a : I → Prop) :
    ∃ s : ℕ → Set Ω, generateFrom (range s) ≤ F ∧
      ∀ i, a i → MeasurableSet[r i ⊔ F] (E i) → MeasurableSet[r i ⊔ generateFrom (range s)] (E i) := by
  let J := {i : I // a i ∧ MeasurableSet[r i ⊔ F] (E i)}
  have w (i : J) : MeasurableSet[thin (r i.val) F] (E i.val) := thin_le _ i.property.2
  unfold thin at w
  change ∀ i : J, ∃ S : Set (Set Ω), S.Countable ∧ generateFrom S ≤ F ∧
    MeasurableSet[r i.val ⊔ generateFrom S] (E i.val) at w
  choose S c l e using w
  let L := generateFrom (⋃ i, S i)
  have gen : @CountablyGenerated Ω L := ⟨_,countable_iUnion c,rfl⟩
  refine ⟨@natGeneratingSequence Ω L gen,?_⟩
  rw [@generateFrom_natGeneratingSequence Ω L gen]
  refine ⟨generateFrom_le ?_,fun i hi h => ?_⟩
  · intro A m
    obtain ⟨n,k⟩ := mem_iUnion.mp m
    exact l n _ (measurableSet_generateFrom k)
  let t : J := ⟨i,hi,h⟩
  exact (sup_le_sup_left (generateFrom_mono (subset_iUnion S t)) (r i)) _ (e t)
end SimplexRemoval
