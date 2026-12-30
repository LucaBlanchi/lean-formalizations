module
public import Proofs.Bands.Freedom

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

variable {E D J B : Type} [Group E] [Group D] [Group J] [Group B] {ι : Type}
variable (p : FreeGroup ι →* B) (hp : Surjective p) (j : B →* J)

lemma outer [Group.IsFinitelyPresented J] [Finite ι] [Group.IsPerfect E]
    (k : E →* Presented p hp j) (hk : Injective k)
    (control : ∀ d : ℝ, 0 ≤ d → ∀ q : Dual E, QM d q → ∃ v, QM d v ∧
        v.comp (push k) = q ∧ v.comp (push (base p hp j)) = 0) :
    ∃ (H : Type) (_ : Group H), Group.IsFinitelyPresented H ∧ Group.IsPerfect H ∧
      ∃ i : E →* H, Injective i ∧ Preserves i := by
  have : Group.IsFinitelyPresented (Presented p hp j) :=
    finite_presentation p hp j (FreeGroup.closure_range_of ι) (Set.finite_range _)
  obtain ⟨_,φ,hφ,_⟩ := Group.IsFinitelyPresented.out (G:=J)
  obtain ⟨s,hs,hf⟩ := Group.fg_iff.mp (Group.fg_of_surjective hφ)
  obtain ⟨H,gH,fH,hH,i,hi,ex⟩ := attach_all _ ((hf.image _).union ((Set.finite_range _).image _))
    (enough p hp j hs)
  refine ⟨H,gH,fH,hH,i.comp k,hi.comp hk,?_⟩
  intro d hd q hq
  obtain ⟨v,hv,ek,eb⟩ := control d hd q hq
  obtain ⟨a,ea,et⟩ := adjust p hp j v
  obtain ⟨w,hw,ew⟩ := ex d hd _ (subtract hv a) (by
    rintro _ (⟨x,_,rfl⟩|⟨_,⟨x,rfl⟩,rfl⟩)
    · rw [LinearMap.sub_apply,eval_atom,← MonoidHom.comp_apply,ea,← push_atom,
          ← LinearMap.comp_apply,eb]
      simp
    · exact sub_eq_zero.mpr (et x).symm)
  refine ⟨w,hw,?_⟩
  rw [push_comp,← LinearMap.comp_assoc,ew]
  apply dual_ext
  intro x
  have hx : a (k x) = 1 := from_perfect (a.comp k) x
  rw [← ek,LinearMap.comp_apply,LinearMap.comp_apply,push_atom,LinearMap.sub_apply,eval_atom,hx]
  simp

lemma perfect_out [Group.IsFinitelyPresented J] [Group.IsPerfect E] [Group.FG (DoubleFree D)]
    (i : E →* D) (j : DoubleFree D →* J)
    (hi : Injective i) (hi' : Preserves i) (hj : Injective j) (lift : Lifts E) :
    ∃ (H : Type) (_ : Group H), Group.IsFinitelyPresented H ∧ Group.IsPerfect H ∧
      ∃ k : E →* H, Injective k ∧ Preserves k := by
  obtain ⟨S,hS,p,hp⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.mp
    (inferInstance : Group.FG (DoubleFree D))
  have : Finite S := hS
  obtain ⟨k,hk,h⟩ := diagonal_control i j (cover p hp) hi hi' hj lift
  exact outer p hp j k hk h

end DiagonalAmalgam.Bands
