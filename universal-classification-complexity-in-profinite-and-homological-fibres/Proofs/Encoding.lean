module

public import Proofs.Generators
public import Proofs.Completion
public import Proofs.RankFour

@[expose] public noncomputable section

namespace ProfiniteFibres

open CategoryTheory

variable {X J : Type} [Group J]

def Scheme {W : Type} [Group W] (σ : W →* MulAut Plane) :=
  ∃ (ρ : W →* GL (Fin 2)), (∀ w a, ρ w (inc a) = inc (σ w a)) ∧
    Hereditary ρ ∧ ∃ (J : Type) (_ : Group J) (P : GL (Fin 2) →* J),
    Function.Injective (P.comp ρ) ∧
      Subgroup.Commensurable.commensurator (P.comp ρ).range = (P.comp ρ).range

lemma Scheme.rigid {W : Type} [Group W] {σ : W →* MulAut Plane} (h : Scheme σ) :
    Rigid σ := by
  obtain ⟨ρ,hρ,hi,J,_,P,hp,hc⟩ := h
  exact projective_rigid σ ρ hρ hi P hp hc

variable (S : Set (FreeGroup X))
  (hc : Function.Injective (MulAut.conj : PresentedGroup S →* MulAut (PresentedGroup S)))
  (hi : Invisible (PresentedGroup S)) (σ : Double (FreeGroup X) →* MulAut Plane)

include hc hi σ in
abbrev GroupCode (s : FreeGroup X) := (canonical S hc hi).GroupAt σ s

def GoodCodes (S : Set (FreeGroup X))
    (hc : Function.Injective (MulAut.conj : PresentedGroup S →* MulAut (PresentedGroup S)))
    (hi : Invisible (PresentedGroup S)) (σ : Double (FreeGroup X) →* MulAut Plane) :=
  (∀ s, Group.IsFinitelyPresented (GroupCode S hc hi σ s) ∧
    Group.ResiduallyFinite (GroupCode S hc hi σ s) ∧ NoTorsion (GroupCode S hc hi σ s)) ∧
  ∀ s t, Nonempty (Hat (GroupCode S hc hi σ s) ≅ Hat (GroupCode S hc hi σ t)) ∧
    ((PresentedGroup.mk S s)⁻¹ ≠ PresentedGroup.mk S t →
     (Nonempty (GroupCode S hc hi σ s ≃* GroupCode S hc hi σ t) ↔
       PresentedGroup.mk S s = PresentedGroup.mk S t) ∧
     (AbstractComm (GroupCode S hc hi σ s) (GroupCode S hc hi σ t) ↔
       PresentedGroup.mk S s = PresentedGroup.mk S t))

theorem conditional [Nonempty X] [Finite X] [Finite S] (hr : Rigid σ) :
    GoodCodes S hc hi σ := by
  let I := canonical S hc hi
  have := free_infinite (Alphabet S)
  have := residual_four
  have := fp_four
  have := double_free_residual (Alphabet S)
  constructor
  · intro s
    exact ⟨finite_extension _,residual_base _,no_torsion (free_no_torsion _) _⟩
  intro s t
  refine ⟨I.one_genus (doubled σ) s t,?_⟩
  intro he
  have h₁ : PresentedGroup.mk S s = PresentedGroup.mk S t →
      Nonempty (GroupCode S hc hi σ s ≃* GroupCode S hc hi σ t) :=
    fun h => I.same_word (doubled σ) h
  have h₂ : Nonempty (GroupCode S hc hi σ s ≃* GroupCode S hc hi σ t) →
      AbstractComm (GroupCode S hc hi σ s) (GroupCode S hc hi σ t) :=
    fun h => iso_comm h.some
  have h₃ : AbstractComm (GroupCode S hc hi σ s) (GroupCode S hc hi σ t) →
      PresentedGroup.mk S s = PresentedGroup.mk S t :=
    fun h => (I.compare hr (double_radical _) s t h).resolve_right he
  exact ⟨⟨h₃ ∘ h₂,h₁⟩,⟨h₃,h₂ ∘ h₁⟩⟩

end ProfiniteFibres
