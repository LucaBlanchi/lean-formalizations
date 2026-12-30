module
public import Proofs.Bands.Super

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

variable {G H : Type} [Group G] [Group H]

lemma factors {A B : Type} [Group A] [Group B] [Group.IsPerfect G] (C : Central A B)
    (f g : G →* A) (he : C.π.comp f = C.π.comp g) : f = g :=
  MonoidHom.ext fun _ => agree C f g (DFunLike.congr_fun he) Group.IsPerfect.mem_commutator

lemma retract {ι : Type} (p : FreeGroup ι →* G) (hp : Surjective p) [Group.IsPerfect H]
    (C : Central H G) (hl : Lifts H) : ∃ f : H →* Cover p, Injective f ∧ Preserves f := by
  obtain ⟨q,hq⟩ := lift_free C p
  obtain ⟨t,ht⟩ := descend_factor p q (fun a ha b =>
    Subgroup.mem_center_iff.mp (C.central (show C.π (q a) = 1 from (hq a).trans ha)) (q b))
  have et : C.π.comp t = (cover p hp).π := by
    apply MonoidHom.ext
    intro x
    obtain ⟨x,rfl⟩ := proj_onto p x
    rw [MonoidHom.comp_apply,ht,hq]
    rfl
  obtain ⟨f,hf⟩ := hl (cover p hp) C.π
  have inv : t.comp f = MonoidHom.id H := factors C _ _ (by rw [← MonoidHom.comp_assoc,et,hf];rfl)
  refine ⟨f,LeftInverse.injective (g:=t) (fun x => DFunLike.congr_fun inv x),?_⟩
  intro d _ v hv
  refine ⟨_,hv.pull t,?_⟩
  rw [LinearMap.comp_assoc,← push_comp,inv]
  exact dual_ext (by simp)

lemma embed_cover {ι : Type} [Finite ι] [Group.IsFinitelyPresented H] (p : FreeGroup ι →* G)
    (hp : Surjective p) (j : G →* H) (hj : Injective j) :
    ∃ (J : Type) (_ : Group J), Group.IsFinitelyPresented J ∧ ∃ f : Cover p →* J, Injective f := by
  let C := cover p hp
  let i := C.pair.comp ((MonoidHom.id _).prod (1 : Cover p →* Cover p))
  have h : Injective i := by
    rw [← MonoidHom.ker_eq_bot_iff]
    apply bot_unique
    intro a ha
    have e : (a,1) ∈ C.diagonal := (QuotientGroup.eq_one_iff _).mp ha
    exact e.1
  exact ⟨Presented p hp j,inferInstance,finite_presentation p hp j
    (FreeGroup.closure_range_of ι) (Set.finite_range _), (second j C.edge).comp i,
    (second_injective _ _ hj C.edge_injective).comp h⟩

lemma promote_cover [Group.FG G] [Group.IsPerfect G] [Group.IsFinitelyPresented H]
    (j : G →* H) (hj : Injective j) :
    ∃ (U : Type) (_ : Group U), Group.FG U ∧ Group.IsPerfect U ∧ Lifts U ∧
      Nonempty (Central U G) ∧ ∃ (V : Type) (_ : Group V), Group.IsFinitelyPresented V ∧
        Group.IsPerfect V ∧ Lifts V ∧ ∃ k : U →* V, Injective k ∧ Preserves k := by
  obtain ⟨S,hS,p,hp⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.mp (inferInstance : Group.FG G)
  have : Finite S := hS
  obtain ⟨u,hu,hu'⟩ := letters p hp
  let R : Set (FreeGroup S) := p.ker
  have hr : Subgroup.normalClosure R = p.ker :=
    le_antisymm (Subgroup.normalClosure_le_normal (fun _ x => x)) Subgroup.subset_normalClosure
  obtain ⟨C⟩ := to_base u R p hp hu hr
  have := hull_perfect u R hu'
  have hl : Lifts (hull u R) := hull_lifts u R hu'
  have := Group.fg_of_surjective (proj_onto p)
  obtain ⟨f,hf,pf⟩ := retract p hp C hl
  obtain ⟨J,gJ,hJ,k,hk⟩ := embed_cover p hp j hj
  exact ⟨hull u R,inferInstance,Group.fg_of_surjective (onto₀ u R),inferInstance,hl,⟨C⟩,
    promote hl f hf pf k hk⟩

end DiagonalAmalgam.Bands
