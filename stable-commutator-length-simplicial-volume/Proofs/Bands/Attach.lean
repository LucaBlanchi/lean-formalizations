module
public import Proofs.Stages
public import Mathlib.GroupTheory.IsPerfect
@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

variable {G H : Type} [Group G] [Group H]

abbrev Cyc := Multiplicative ℤ

lemma fp_attach [Group.IsFinitelyPresented G] [Group.IsFinitelyPresented H]
    (l : Cyc →* G) (r : Cyc →* H) : Group.IsFinitelyPresented (Amalgam l r) := by
  let f : Coprod G H →* Amalgam l r := Coprod.lift (first l r) (second l r)
  have ext' {K : Type} [Group K] (p q : Amalgam l r →* K) (h : p.comp f = q.comp f) : p = q := by
    apply PushoutI.hom_ext_nonempty
    rintro (_|_)
    · exact congrArg (fun u : Coprod G H →* K => u.comp Coprod.inl) h
    · exact congrArg (fun u : Coprod G H →* K => u.comp Coprod.inr) h
  let a := Multiplicative.ofAdd (1:ℤ)
  let z : Coprod G H := Coprod.inl (l a) * (Coprod.inr (r a))⁻¹
  have hz : f z = 1 := by simp [z,f,amalgam_edge]
  have lift {K : Type} [Group K] (g : Coprod G H →* K) (hg : g z = 1) :
      ∃ t : Amalgam l r →* K, t.comp f = g := by
    have e : (g.comp Coprod.inl).comp l = (g.comp Coprod.inr).comp r := by
      apply MonoidHom.ext_mint
      simpa [z,a,mul_inv_eq_one] using hg
    obtain ⟨t,hl,hr⟩ := universal l r _ _ e
    exact ⟨t,Coprod.hom_ext hl hr⟩
  apply Group.IsFinitelyPresented.of_surjective f
  · obtain ⟨t,ht⟩ := lift f.rangeRestrict (Subtype.ext hz)
    have hu : f.range.subtype.comp t = MonoidHom.id _ := by
      apply ext'
      rw [MonoidHom.comp_assoc,ht];rfl
    intro x
    have hx : (f.range.subtype.comp t) x ∈ f.range := (t x).property
    rw [hu] at hx
    exact hx
  let N := Subgroup.normalClosure ({z} : Set (Coprod G H))
  refine ⟨{z},Set.finite_singleton _,le_antisymm (Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.mpr hz)) ?_⟩
  obtain ⟨t,ht⟩ := lift (QuotientGroup.mk' N)
    ((QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton z)))
  intro x hx
  apply (QuotientGroup.eq_one_iff (N:=N) x).mp
  change QuotientGroup.mk' N x = 1
  rw [← ht,MonoidHom.comp_apply,show f x = 1 from hx,map_one]

lemma from_perfect [Group.IsPerfect G] {K : Type} [CommGroup K] (p : G →* K) (x : G) : p x = 1 :=
  Abelianization.commutator_subset_ker p Group.IsPerfect.mem_commutator

lemma perfect_of_abelian (h : ∀ (K : Type) [CommGroup K], ∀ (p : G →* K), p = 1) :
    Group.IsPerfect G := by
  rw [Group.isPerfect_def,← Abelianization.ker_of,h _ (Abelianization.of (G:=G))]
  simp

end DiagonalAmalgam.Bands
