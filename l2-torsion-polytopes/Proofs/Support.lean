module

public import Proofs.Differential

@[expose] public noncomputable section

namespace FoxPolytopes

open MonoidAlgebra Classical

variable {A G H : Type} [Group A] [Group G] [CommGroup H]

def augmentation (G : Type) [Group G] := lift ℤ ℤ G (1 : G →* ℤ)

lemma augment_signed (l : List (G × Bool)) :
    augmentation G (signed l) = total l := by
  induction l with
  | nil => simp [signed,total]
  | cons p l ih =>
    unfold signed total augmentation at *
    simp [ih,lift_single]

lemma signed_project (π : G →* H) (l : List (G × Bool)) :
    mapDomainRingHom ℤ π (signed l) = signed (l.map (project π)) := by
  induction l with
  | nil => simp [signed]
  | cons p l ih =>
    change mapDomainRingHom ℤ π (single p.1 (sign p.2) + signed l) =
      single (π p.1) (sign p.2) + signed (l.map (project π))
    rw [map_add,ih]
    exact congrArg (· + signed (l.map (project π))) mapDomain_single

lemma total_project (π : G →* H) (l : List (G × Bool)) :
    total (l.map (project π)) = total l := by simp [total,project,Function.comp_def]

lemma no_cancel (π : G →* H) (β : H) (x : G) (l : List (G × Bool))
    (hl : ∀ p ∈ l, tagged β (project π p)) :
    (if π x = β then (signed l).coeff x ≤ 0 else 0 ≤ (signed l).coeff x) ∧
    ((signed l).coeff x ≠ 0 ↔ ∃ p ∈ l, p.1 = x) := by
  induction l with
  | nil => simp [signed]
  | cons p l ih =>
    obtain ⟨hb,he⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have ht : p.2 = false ↔ π p.1 = β := hl p (by simp)
    change (if π x = β then (single p.1 (sign p.2) + signed l).coeff x ≤ 0
      else 0 ≤ (single p.1 (sign p.2) + signed l).coeff x) ∧
      ((single p.1 (sign p.2) + signed l).coeff x ≠ 0 ↔ _)
    simp only [coeff_add,coeff_single,Finsupp.add_apply,Finsupp.single_apply,
      List.mem_cons,or_and_right,exists_or,exists_eq_left]
    by_cases h : p.1 = x
    · subst x
      cases h' : p.2 <;> simp [h'] at ht <;> simp [ht,sign] at hb ⊢ <;> omega
    · simp [h,hb,he]

lemma projected_support (π : G →* H) (β : H) (l : List (G × Bool))
    (hl : ∀ p ∈ l, tagged β (project π p)) (v : H) :
    v ∈ (signed l).coeff.support.image π ↔ ∃ p ∈ l, π p.1 = v := by
  simp only [Finset.mem_image,Finsupp.mem_support_iff,(no_cancel π β _ l hl).2]
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨_,hp,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,⟨_,hp,rfl⟩,rfl⟩

def Exact (f : G →* H) (V : Finset H) (q : RingOf G) :=
  augmentation G q = 1 ∧ q.coeff.support.image f = V ∧
  (mapDomainRingHom ℤ f q).coeff.support = V

lemma support_formula {l : List (A × Bool)} {V : Finset H} {π : A →* H}
    (hl : prescribes π V l) {d : Free A → RingOf (Final l)} (hd : IsFox (quotient l) d) :
    Exact (π.comp (retract l)) V (d (relator l)) := by
  let f := π.comp (retract l)
  let L := terms (quotient l) 1 l
  have he : L.map (project f) = l.map (project π) := projection l π 1 (map_one _) l
  obtain ⟨_,_,ht,hV,β,hβ⟩ := hl
  have tags : ∀ p ∈ l.map (project π), tagged β p := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact hβ q hq
  have tagsL : ∀ p ∈ L, tagged β (project f p) := by
    intro p hp
    exact tags _ (he ▸ List.mem_map_of_mem hp)
  rw [hd.formula]
  unfold Exact
  refine ⟨?_,?_,?_⟩
  · rw [augment_signed,← total_project f L,he,total_project,ht]
  · ext v
    rw [projected_support f β L tagsL,hV]
    change (∃ p ∈ L, (project f p).1 = v) ↔ ∃ p ∈ l, (project π p).1 = v
    simpa only [List.map_map,List.mem_map,Function.comp_apply] using
      (show v ∈ (L.map (project f)).map Prod.fst ↔ v ∈ (l.map (project π)).map Prod.fst by rw [he])
  · rw [signed_project,he]
    ext v
    have Htags : ∀ p ∈ l.map (project π), tagged β (project (MonoidHom.id H) p) := tags
    rw [Finsupp.mem_support_iff,(no_cancel (MonoidHom.id H) β v _ Htags).2,hV]
    simp [project,or_and_right,exists_or]

end FoxPolytopes
