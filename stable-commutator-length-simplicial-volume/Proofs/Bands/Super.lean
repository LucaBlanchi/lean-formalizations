module
public import Proofs.Bands.Inject

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

variable {G H : Type} [Group G] [Group H]

lemma envelope (G : Type) [Group G] [Group.IsFinitelyPresented G] [Group.IsPerfect G] :
    ∃ (L : Type) (_ : Group L), Group.IsFinitelyPresented L ∧ Group.IsPerfect L ∧
      Lifts L ∧ Nonempty (Central L G) := by
  obtain ⟨n,p,hp,R,hr,hR⟩ := Group.IsFinitelyPresented.out (G:=G)
  obtain ⟨u,hu,hu'⟩ := letters p hp
  exact ⟨_,inferInstance,fp_hull u R hr,hull_perfect u R hu',hull_lifts u R hu',
    to_base u R p hp hu hR⟩

lemma promote [Group.IsPerfect G] (lift : Lifts G)
    {D J : Type} [Group D] [Group.FG D] [Group J] [Group.IsFinitelyPresented J]
    (i : G →* D) (hi : Injective i) (hp : Preserves i) (j : D →* J) (hj : Injective j) :
    ∃ (L : Type) (_ : Group L), Group.IsFinitelyPresented L ∧ Group.IsPerfect L ∧
      Lifts L ∧ ∃ k : G →* L, Injective k ∧ Preserves k := by
  have : Group.FG (DoubleFree D) := double_fg
  obtain ⟨f,hf⟩ := double_inj j hj
  obtain ⟨P,_,fp,pe,e,he,qe⟩ := perfect_out i f hi hp hf lift
  obtain ⟨L,_,fl,pl,hl,⟨C⟩⟩ := envelope P
  obtain ⟨k,hk⟩ := lift C e
  have inj : Injective k := by
    intro x y heq
    apply he
    rw [← hk,MonoidHom.comp_apply,MonoidHom.comp_apply,heq]
  refine ⟨L,inferInstance,fl,pl,hl,k,inj,?_⟩
  intro d hd q hq
  obtain ⟨v,hv,eq⟩ := qe d hd q hq
  exact ⟨_,hv.pull C.π,by rw [LinearMap.comp_assoc,← push_comp,hk,eq]⟩

end DiagonalAmalgam.Bands
