module

public import Proofs.Size

@[expose] public noncomputable section

namespace FoxPolytopes

open Classical MonoidAlgebra

variable {G H : Type} [Group G] [CommGroup H]

omit [CommGroup H] in
lemma unit_labels (V : Finset H) (hV : V.Nonempty) :
    ∃ (l : List (H × Bool)) (β : H), total l = 1 ∧
      (∀ v, v ∈ V ↔ ∃ p ∈ l, p.1 = v) ∧ ∀ p ∈ l, tagged β p ∨ V.card = 1 := by
  by_cases hn : V.card = 1
  · obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hn
    subst V
    exact ⟨[(v,true)],v,by simp [total,sign],by simp [eq_comm],fun _ _ => .inr hn⟩
  have hp := Finset.card_pos.mpr hV
  obtain ⟨α,hα,β,hβ,ha⟩ := Finset.one_lt_card.mp (show 1 < V.card by omega)
  let l := (V.erase β).toList
  have hl : β ∉ l := by simp [l]
  have hne : l ≠ [] := by
    have hh : α ∈ l := by simp [l,ha,hα]
    exact fun e => by simp [e] at hh
  refine ⟨(α,true)::pairs β l,β,?_,?_,?_⟩
  · change sign true + total (pairs β l) = _
    rw [pairs_total,add_zero]; rfl
  · intro v
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,pairs_support,
      hne,ne_eq,not_false_eq_true,and_true]
    simp only [l,Finset.mem_toList,Finset.mem_erase]
    grind
  · intro p hp
    left
    rcases List.mem_cons.mp hp with rfl|hp
    · simp [tagged,ha]
    exact pairs_signs hl _ hp

theorem unit_proof (π : G →* H) (hπ : Function.Surjective π)
    (V : Finset H) (hV : V.Nonempty) :
    ∃ q, Exact π V q := by
  by_cases hn : V.card = 1
  · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hn
    obtain ⟨g,rfl⟩ := hπ v
    refine ⟨single g 1,?_,?_,?_⟩
    · simp [augmentation,lift_single]
    · simp
    · change (mapDomain π (single g (1:ℤ))).coeff.support = _
      simp
  obtain ⟨l,β,ht,hv,hβ⟩ := unit_labels V hV
  choose f hf using hπ
  let L := l.map (fun p => (f p.1,p.2))
  have he : L.map (project π) = l := by simp [L,project,Function.comp_def,hf]
  have htag : ∀ p ∈ L, tagged β (project π p) :=
    fun p hp => (hβ _ (he ▸ List.mem_map_of_mem hp)).resolve_right hn
  refine ⟨signed L,?_,?_,?_⟩
  · rw [augment_signed,← total_project π L,he,ht]
  · ext v
    rw [projected_support π β L htag,hv]
    simpa only [List.map_map,List.mem_map,Function.comp_apply,project] using
      (show v ∈ (L.map (project π)).map Prod.fst ↔ v ∈ l.map Prod.fst by rw [he])
  · rw [signed_project,he]
    ext v
    have Htag : ∀ p ∈ l, tagged β (project (MonoidHom.id H) p) :=
      fun p hp => (hβ _ hp).resolve_right hn
    rw [Finsupp.mem_support_iff,(no_cancel (MonoidHom.id H) β v l Htag).2,hv]

end FoxPolytopes
