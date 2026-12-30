module
public import Proofs.Bands.Grun

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

open scoped commutatorElement
variable {G H L B : Type} [Group G] [Group H] [Group L] [Group B] {ι : Type}

lemma letters [Group.IsPerfect G] (p : FreeGroup ι →* G) (hp : Surjective p) :
    ∃ u : FreeGroup ι →* FreeGroup ι, (∀ x, p (u x) = p x) ∧ ∀ x, u x ∈ commutator (FreeGroup ι) := by
  have he : (commutator (FreeGroup ι)).map p = ⊤ := by
    rw [commutator_def,Subgroup.map_commutator,Subgroup.map_top,MonoidHom.range_eq_top_of_surjective p hp,
      ← commutator_def,Group.IsPerfect.commutator_eq_top]
  have h (i : ι) : p (FreeGroup.of i) ∈ (commutator (FreeGroup ι)).map p := he.symm ▸ Subgroup.mem_top _
  choose t ht ht' using (show ∀ i, ∃ t ∈ commutator (FreeGroup ι), p t = p (FreeGroup.of i) from h)
  let v := FreeGroup.lift (fun i => (⟨t i,ht i⟩ : commutator (FreeGroup ι)))
  let u := (commutator (FreeGroup ι)).subtype.comp v
  have e : p.comp u = p := by
    ext x
    simp [u,v,ht']
  exact ⟨u,DFunLike.congr_fun e,fun x => (v x).property⟩

variable (u : FreeGroup ι →* FreeGroup ι) (R : Set (FreeGroup ι))

def impose : Set (FreeGroup ι) :=
  Set.range (fun i => FreeGroup.of i * (u (FreeGroup.of i))⁻¹) ∪
  (fun t : ι × FreeGroup ι => ⁅FreeGroup.of t.1,t.2⁆) '' (Set.univ ×ˢ R)

abbrev hull := FreeGroup ι ⧸ Subgroup.normalClosure (impose u R)
def π₀ : FreeGroup ι →* hull u R := QuotientGroup.mk' _

lemma onto₀ : Surjective (π₀ u R) := QuotientGroup.mk'_surjective _

lemma fp_hull [Finite ι] (hr : R.Finite) : Group.IsFinitelyPresented (hull u R) :=
  Group.IsFinitelyPresented.quotient _ ⟨impose u R,
    (Set.finite_range _).union ((Set.finite_univ.prod hr).image _),rfl⟩

lemma killed₀ {w : FreeGroup ι} (h : w ∈ impose u R) : π₀ u R w = 1 :=
  (QuotientGroup.eq_one_iff w).mpr (Subgroup.subset_normalClosure h)

lemma u_ident : (π₀ u R).comp u = π₀ u R := by
  ext i
  have h := killed₀ u R (Or.inl ⟨i,rfl⟩)
  rw [map_mul,map_inv,mul_inv_eq_one] at h
  exact h.symm

lemma hull_perfect (hu : ∀ x, u x ∈ commutator (FreeGroup ι)) : Group.IsPerfect (hull u R) := by
  apply perfect_of_abelian
  intro K _ p
  apply MonoidHom.ext
  intro z
  obtain ⟨x,rfl⟩ := onto₀ u R z
  rw [← u_ident u R]
  exact Abelianization.commutator_subset_ker (p.comp (π₀ u R)) (hu x)

end DiagonalAmalgam.Bands
