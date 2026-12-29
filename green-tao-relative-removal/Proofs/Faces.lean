module
public import Proofs.Prune
@[expose] public section
open MeasureTheory MeasurableSpace Set Filter
namespace SimplexRemoval
variable {Ω I J : Type*} {m : MeasurableSpace Ω}
variable {μ ν : Measure[m] Ω} [IsProbabilityMeasure μ]

abbrev lower (F : Finset J → MeasurableSpace Ω) (S : Finset J) :=
  ⨆ T, ⨆ (_ : T ⊂ S), F T

abbrev others (F : Finset J → MeasurableSpace Ω) (S : Finset J) :=
  ⨆ T : Finset J, ⨆ (_ : T.card ≤ S.card ∧ ¬ S ⊆ T), F T

abbrev part (F : Finset J → MeasurableSpace Ω) (D : Finset (Finset J)) (S : Finset J) :=
  ⨆ T ∈ D, ⨆ (_ : T ⊆ S), F T

variable {F : Finset J → MeasurableSpace Ω} {D : Finset (Finset J)} {T S : Finset J}

theorem part_le (h : Monotone F) : part F D S ≤ F S :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun h' => h h'

theorem part_in (ht : T ∈ D) (hs : T ⊆ S) : F T ≤ part F D S :=
  le_iSup_of_le T (le_iSup_of_le ht (le_iSup_of_le hs le_rfl))

theorem lower_le (h : Monotone F) : lower F S ≤ F S :=
  iSup_le fun _ => iSup_le fun h' => h h'.1

theorem positive_bot {e : I → Finset J} (h : ∀ i : I, part F ∅ (e i) ≤ ⊥) :
    Positive μ ν (fun i => part F ∅ (e i)) := by
  intro E he hp
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hp.ne'
  have hu (i) : E i = univ :=
    (measurableSet_bot_iff.mp (h i _ (he i))).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨x,mem_iInter.mp hx i⟩)
  simp [hu]

theorem positive_induction [Fintype I] (e : I → Finset J) (mono : Monotone F)
    (bound : ∀ S, F S ≤ m)
    (indep : ∀ S, (∃ i, S ⊆ e i) → Relative μ (F S) (others F S) (lower F S))
    (dom : ∀ i, LocalAC μ ν (F (e i)))
    (D : Finset (Finset J)) (down : ∀ S ∈ D, ∀ T, T ⊆ S → T ∈ D)
    (used : ∀ S ∈ D, ∃ i, S ⊆ e i) :
    Positive μ ν (fun i => part F D (e i)) := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases ne : D.Nonempty
    · obtain ⟨S,hs,hmax⟩ := D.exists_max_image Finset.card ne
      have nsub (T) (ht : T ∈ D.erase S) : ¬ S ⊆ T := by
        intro h
        obtain ⟨hn,ht'⟩ := Finset.mem_erase.mp ht
        exact hn (Finset.eq_of_subset_of_card_le h (hmax _ ht')).symm
      have down' : ∀ X ∈ D.erase S, ∀ Y, Y ⊆ X → Y ∈ D.erase S := by
        intro X hx Y hy
        refine Finset.mem_erase.mpr ⟨?_,down X (Finset.mem_of_mem_erase hx) Y hy⟩
        rintro rfl
        exact nsub X hx hy
      have ih' := ih _ (Finset.erase_ssubset hs) down'
        (fun X hx => used X (Finset.mem_of_mem_erase hx))
      have below (i : I) : part F (D.erase S) (e i) ≤ others F S := by
        refine iSup_le fun T => iSup_le fun ht => iSup_le fun _ => ?_
        exact le_iSup_of_le T (le_iSup_of_le
          ⟨hmax T (Finset.mem_of_mem_erase ht),nsub T ht⟩ le_rfl)
      have rest_le : others F S ≤ m :=
        iSup_le fun T => iSup_le fun _ => bound T
      refine prune rest_le below (bound S) (lower_le mono) (indep _ (used _ hs))
        (fun i => S ⊆ e i) (used _ hs) ?_ ?_ ih'
      · intro i hi
        refine ⟨?_,?_,(dom i).shrink (sup_le (part_le mono) (mono hi))⟩
        · refine iSup_le fun T => iSup_le fun h => ?_
          obtain ⟨ht,hne⟩ := Finset.ssubset_iff_subset_ne.mp h
          exact part_in (Finset.mem_erase.mpr ⟨hne,down S hs T ht⟩) (ht.trans hi)
        · refine iSup_le fun T => iSup_le fun ht => iSup_le fun he => ?_
          by_cases h : T = S
          · subst T; exact le_sup_right
          · exact le_sup_of_le_left (part_in (Finset.mem_erase.mpr ⟨h,ht⟩) he)
      · intro i hi
        refine iSup_le fun T => iSup_le fun ht => iSup_le fun he => ?_
        exact part_in (Finset.mem_erase.mpr ⟨fun h => hi (h ▸ he),ht⟩) he
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
      exact positive_bot (e := e) (by simp [part])

theorem positive [Fintype I] (e : I → Finset J) (mono : Monotone F)
    (bound : ∀ S, F S ≤ m)
    (indep : ∀ S, (∃ i, S ⊆ e i) → Relative μ (F S) (others F S) (lower F S))
    (dom : ∀ i, LocalAC μ ν (F (e i))) :
    Positive μ ν (fun i => F (e i)) := by
  classical
  let D := Finset.univ.biUnion fun i => (e i).powerset
  have hd (S) : S ∈ D ↔ ∃ i, S ⊆ e i := by simp [D]
  have down : ∀ S ∈ D, ∀ T, T ⊆ S → T ∈ D := by
    intro S hs T ht
    obtain ⟨i,hi⟩ := (hd _).mp hs
    exact (hd _).mpr ⟨i,ht.trans hi⟩
  intro E he hq
  apply positive_induction e mono bound indep dom D down (fun S => (hd S).mp) E _ hq
  exact fun i => part_in ((hd _).mpr ⟨i,Finset.Subset.refl _⟩) (Finset.Subset.refl _) _ (he i)

end SimplexRemoval
