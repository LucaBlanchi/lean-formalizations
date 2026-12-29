module
public import Proofs.Positive
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
@[expose] public section
open MeasureTheory MeasurableSpace Set Filter
namespace SimplexRemoval
variable {Ω : Type*} {m R r F L : MeasurableSpace Ω}

@[instance_reducible] def traceField (r : MeasurableSpace Ω) (D : Set Ω) : MeasurableSpace Ω where
  MeasurableSet' S := ∃ T, MeasurableSet[r] T ∧ ∀ x ∈ D, x ∈ S ↔ x ∈ T
  measurableSet_empty := ⟨∅,MeasurableSet.empty,by simp⟩
  measurableSet_compl := by
    rintro _ ⟨T,ht,h⟩
    exact ⟨Tᶜ,ht.compl,fun x hx => not_congr (h x hx)⟩
  measurableSet_iUnion := by
    intro f h
    choose T ht he using h
    exact ⟨⋃ n, T n,MeasurableSet.iUnion ht,fun x hx => by
      simp only [mem_iUnion]; exact exists_congr fun n => he n x hx⟩

@[instance_reducible] def stage (r : MeasurableSpace Ω) (s : ℕ → Set Ω) (n : ℕ) :=
  r ⊔ generateFrom (s '' {i | i < n})

def atom (s : ℕ → Set Ω) (n : ℕ) (b : Fin n → Bool) : Set Ω :=
  ⋂ i : Fin n, if b i then s i.val else (s i.val)ᶜ

theorem atom_cover (s : ℕ → Set Ω) (n : ℕ) (x : Ω) :
    ∃ b, x ∈ atom s n b := by
  classical
  refine ⟨fun i => decide (x ∈ s i.val),mem_iInter.mpr fun i => ?_⟩
  by_cases h : x ∈ s i.val <;> simp [h]

theorem atom_meas (s : ℕ → Set Ω) (n : ℕ) (b : Fin n → Bool) (r : MeasurableSpace Ω) :
    MeasurableSet[stage r s n] (atom s n b) := by
  refine MeasurableSet.iInter fun i => ?_
  have hi : MeasurableSet[stage r s n] (s i.val) :=
    (le_sup_right : generateFrom (s '' {i | i < n}) ≤ stage r s n) _
      (measurableSet_generateFrom ⟨i.val,i.isLt,rfl⟩)
  split
  · exact hi
  · exact hi.compl

theorem atom_restrict {s : ℕ → Set Ω} {n : ℕ} (b : Fin n → Bool) :
    stage r s n ≤ traceField r (atom s n b) := by
  refine sup_le (fun D hd => ⟨D,hd,fun _ _ => Iff.rfl⟩) (generateFrom_le ?_)
  rintro _ ⟨i,hi,rfl⟩
  let j : Fin n := ⟨i,hi⟩
  cases h : b j with
  | false =>
    refine ⟨∅,MeasurableSet.empty,?_⟩
    intro x hx
    have H := mem_iInter.mp hx j
    simp [h] at H
    exact iff_of_false H (notMem_empty _)
  | true =>
    refine ⟨univ,MeasurableSet.univ,?_⟩
    intro x hx
    have H := mem_iInter.mp hx j
    simp [h] at H
    exact iff_of_true H (mem_univ _)

theorem stage_le {s : ℕ → Set Ω} (hs : generateFrom (range s) = F) (n : ℕ) :
    stage r s n ≤ r ⊔ F := by
  rw [← hs]
  exact sup_le_sup_left (generateFrom_mono (image_subset_range _ _)) _

theorem stage_mono (r : MeasurableSpace Ω) (s : ℕ → Set Ω) : Monotone (stage r s) :=
  fun _ _ h => sup_le_sup_left (generateFrom_mono (image_mono
    (fun _ hi => lt_of_lt_of_le hi h))) _

theorem stage_sup {s : ℕ → Set Ω} (hs : generateFrom (range s) = F) :
    ⨆ n, stage r s n = r ⊔ F := by
  apply le_antisymm (iSup_le (stage_le hs))
  rw [← hs]
  refine sup_le (le_trans le_sup_left (le_iSup (stage r s) 0)) (generateFrom_le ?_)
  rintro _ ⟨i,rfl⟩
  exact (le_iSup (stage r s) (i+1)) _
    ((le_sup_right : generateFrom (s '' {j | j < i+1}) ≤ stage r s (i+1)) _
      (measurableSet_generateFrom ⟨i,Nat.lt_succ_self i,rfl⟩))

end SimplexRemoval
