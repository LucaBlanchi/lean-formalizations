module

public import Proofs.SurfaceFamily
public import Proofs.BoundedDiagrams

@[expose] public noncomputable section

namespace ProfiniteFibres.Surface
open Classical
open Monoid Machine ProfiniteFibres.Dilation

def Compared (E : ℕ → ℕ → Prop) :=
  ∃ (Y : Type) (_ : Finite Y) (l : List Y) (_ : Base Y ≃* FreeGroup (Fin (2 * l.length)))
    (ρ : ℕ → Base Y →* MulAut RankFour) (H : Type) (_ : Group H) (p : H →* Base Y),
    l ≠ [] ∧ l.Nodup ∧ (∀ i, i ∈ l) ∧ Presentation l p ∧ Function.Surjective p ∧
    Fibre E ρ ∧ Fibre E (fun i => (ρ i).comp p) ∧
    ∀ i j, BoundedDiagrams (1 : Base Y →* Unit) (ρ i) (ρ j) ∧
      BoundedDiagrams (1 : H →* Unit) ((ρ i).comp p) ((ρ j).comp p)

open Filter

variable {G Y X K : Type} [Group G] [Group K] [Group.FG G]
  {π : FreeGroup X →* K} {ρ : FreeGroup X → Base Y →* MulAut RankFour}

theorem finite_comparison (p : G →* Base Y) (hp : Lifts p) (h : Mounted π ρ)
    (a b : FreeGroup X) : BoundedDiagrams (1 : G →* Unit) ((ρ a).comp p) ((ρ b).comp p) := by
  obtain ⟨R,Q,_,_,I,σ,w,_,hw,_,_⟩ := h
  obtain ⟨u,v,hv⟩ := I.align (w a) (w b)
  choose V hV using fun i => hp (v i)
  apply compare_diagrams
  apply diagrams_of_agree _ _ u V _ (fun _ _ => rfl)
  intro F _ _ η
  have := finite_probes RankFour F
  filter_upwards [hv _ (probeAction (doubled σ) F)] with i hi g x
  rw [hw,hw,MonoidHom.comp_apply,MonoidHom.comp_apply,hV]
  exact action_match (doubled σ) (hi (p g)) η x

theorem compared {E : ℕ → ℕ → Prop} (h : WordModel E) : Compared E := by
  obtain ⟨Y,_,_,X,K,_,π,ρ,v,hr,hm,he',hf⟩ := simultaneous h
  obtain ⟨l,hne,hl,hall,hlen⟩ := list_all Y
  let _ := Fintype.ofFinite (Y ⊕ Y)
  let e : Base Y ≃* FreeGroup (Fin (2 * l.length)) := (free_equiv Y).trans (FreeGroup.freeGroupCongr
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact hlen.symm)))
  have := fp l
  have := generated (Base Y)
  have := generated (Closed l)
  have := residual l hl hne
  refine ⟨Y,inferInstance,l,e,fun k => ρ (v k),Closed l,inferInstance,project l,hne,hl,hall,
    presentation l,project_onto l,hf,pullback (torsion l hl hne) (radical l hl hne) _
      (project_onto l) (lifts hl hall) hm hr hf.2.1 he',?_⟩
  intro i j
  exact ⟨finite_comparison (MonoidHom.id _) (fun u => ⟨twist u,fun _ => rfl⟩) hm (v i) (v j),
    finite_comparison (project l) (lifts hl hall) hm (v i) (v j)⟩

end ProfiniteFibres.Surface
