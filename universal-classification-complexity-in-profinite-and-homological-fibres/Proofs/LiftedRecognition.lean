module

public import Proofs.LiftedCompletion
public import Proofs.FreeFamily

@[expose] public noncomputable section

namespace ProfiniteFibres.Surface
open Classical

open CategoryTheory Machine

variable {B R Q G : Type} [Group B] [Group R] [Group Q] [Group G]
  (I : Input B R Q) (p : G →* Double B)

theorem compare {σ : Double R →* MulAut Plane} (hr : Rigid σ)
    (hp : Function.Surjective p) (hb : TrivialRadical G) (s t : R)
    (h : AbstractComm (Via I (doubled σ) p s) (Via I (doubled σ) p t)) :
    I.π s = I.π t ∨ (I.π s)⁻¹ = I.π t := by
  obtain ⟨K,L,_,_,⟨e⟩⟩ := h
  let f := p.comp (down K)
  let g := p.comp ((down L).comp e.toMonoidHom)
  have hg : ((down L).comp e.toMonoidHom).range.FiniteIndex := by
    rw [down_surj _ _ e.surjective]
    infer_instance
  have : f.range.FiniteIndex := Input.finite_image p hp _
  have : g.range.FiniteIndex := Input.finite_image p hp _
  have := Input.finite_image I.left I.left_onto f
  have := Input.finite_image I.left I.left_onto g
  have := Input.finite_image (I.right s) (I.right_onto s) f
  have := Input.finite_image (I.right t) (I.right_onto t) g
  exact I.recognition s t f g (block_test hr _ _ _ _ (induced (preserved hb) e)
    (fun w a => induced_acts (preserved hb) e w a) (induced_injective (preserved hb) e) (scale_ne L) (scale_ne K)
    (induced_hits (preserved hb) e (preserved hb)))

variable {X Y K : Type} [Group K] {π : FreeGroup X →* K}
  {ρ : FreeGroup X → Base Y →* MulAut RankFour}

lemma pullback [Group.IsFinitelyPresented G] [Group.ResiduallyFinite G]
    (ht : NoTorsion G) (hr : TrivialRadical G) (p : G →* Base Y)
    (hp : Function.Surjective p) (hl : Lifts p)
    (h : Mounted π ρ) (hs : FiniteRecipe ρ) {w : ℕ → FreeGroup X}
    (hm : Matrices (fun i => ρ (w i))) {E : ℕ → ℕ → Prop} (he : ∀ i j, π (w i) = π (w j) ↔ E i j) :
    Fibre E (fun i => (ρ (w i)).comp p) := by
  have := generated G
  have := residual_four
  have := fp_four
  have hm' : Matrices (fun i => (ρ (w i)).comp p) := fun g => hm (p g)
  refine ⟨fun i g => blocks_of_recipe hs w i (p g),hm',print_list hm',
    fun _ => ⟨finite_extension _,residual_base _,no_torsion ht _⟩,?_⟩
  obtain ⟨R,Q,_,_,J,σ,v,hσ,hv,heq,hn⟩ := h
  intro i j
  have hv' : ρ = fun a => J.action (doubled σ) (v a) := funext hv
  subst ρ
  rw [← he,← heq]
  let a := v (w i)
  let b := v (w j)
  have h₁ : J.π a = J.π b →
      Nonempty (Via J (doubled σ) p a ≃* Via J (doubled σ) p b) :=
    fun h => same J _ p hl h
  have h₂ : Nonempty (Via J (doubled σ) p a ≃* Via J (doubled σ) p b) →
      AbstractComm (Via J (doubled σ) p a) (Via J (doubled σ) p b) :=
    fun h => iso_comm h.some
  have h₃ : AbstractComm (Via J (doubled σ) p a) (Via J (doubled σ) p b) →
      J.π a = J.π b := fun h => (compare J p hσ hp hr a b h).resolve_right (hn _ _)
  exact ⟨one_genus J _ p hl a b,⟨h₃ ∘ h₂,h₁⟩,⟨h₃,h₂ ∘ h₁⟩⟩

end ProfiniteFibres.Surface
