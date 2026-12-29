module

public import Proofs.Overgroup

@[expose] public noncomputable section

namespace ProfiniteFibres

theorem universal {X : Type} [Finite X] (S : Set (FreeGroup X)) [Finite S] :
    ∃ (Y : Type) (_ : Finite Y) (m : ℕ) (_ : Base Y ≃* FreeGroup (Fin m))
      (ρ : FreeGroup X → Base Y →* MulAut RankFour),
      FiniteRecipe ρ ∧ Classifies (PresentedGroup.mk S) ρ := by
  obtain ⟨K,_,_,_,i,z,hi,hz,hK⟩ := overgroup (PresentedGroup S)
  obtain ⟨Y,hY,ρ,hr,hh,hc⟩ := classification hK z hz (i.comp (PresentedGroup.mk S))
  let _ := Fintype.ofFinite (Y ⊕ Y)
  let e := (free_equiv Y).trans (FreeGroup.freeGroupCongr (Fintype.equivFin (Y ⊕ Y)))
  refine ⟨Y,hY,_,e,ρ,hr,hh,?_⟩
  intro s t
  simpa only [MonoidHom.comp_apply,hi.eq_iff] using hc s t

end ProfiniteFibres
