module

public import Proofs.Single.Pack

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {Q K X I D T : Type} [Group Q] [Field K] [Fintype Q] [Group D]

variable (P : Panel Q X I) (ρ : T → D) (keep : I → Prop) (f : D × Q → K)

variable (S : Set (Expr X T)) [Fintype X] [Fintype I]

variable [NeZero (Nat.card Q : K)]

theorem decode : compatible P ρ keep f S ↔ f ∈ (pack P ρ keep S K).range := by
  constructor
  · intro ⟨hm,hc,hl,hz⟩
    let g : X → D → P.Cell K := fun x d => ⟨main P f x d, _, rfl⟩
    have hg := (coordinates P ρ S g).mp hc
    let v : Data P K ρ keep S :=
      (fun j => ⟨_,hg j⟩, fun i => ⟨side P f i 1, by
        unfold bits
        split
        · exact ⟨_,rfl⟩
        · exact hz i ‹_›⟩)
    have hv (x : X) (d : D) : inputs P ρ keep S v x d = g x d :=
      (basis P K).symm_apply_apply _
    refine ⟨v,?_⟩
    funext z; rcases z with ⟨d,q⟩
    change P.assemble (fun x => (inputs P ρ keep S v x d).val) (fun i => side P f i 1) q = f (d,q)
    simp only [hv,← fun i => hl i d]
    exact congrFun (hm d).symm q
  rintro ⟨v,rfl⟩
  have he := unpack P ρ keep S v
  refine ⟨fun d => ?_,?_,fun i d => ?_,fun i hi => ?_⟩
  · simp only [(he d).1,(he d).2]; rfl
  · have hh := (coordinates P ρ S (inputs P ρ keep S v)).mpr (by
      intro j
      simp only [inputs,LinearEquiv.apply_symm_apply]
      exact (v.1 j).property)
    simp only [fun d x => (he d).1 x]
    exact hh
  · rw [(he d).2,(he 1).2]
  rw [(he 1).2]
  have hu := (v.2 i).property
  unfold bits at hu; split at hu
  · contradiction
  exact hu

end PadicBetti.Single
