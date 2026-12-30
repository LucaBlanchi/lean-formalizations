module

public import Proofs.SectionComparison

@[expose] public noncomputable section

namespace ProfiniteFibres.Bounded
open Classical
variable {G D : Type} [Group G] [Group D] {f g : C G}

def Contractive (p : G →* D) :=
  (∀ f, Cochain ⊤ f → Cochain ⊤ (pull p f)) ∧
  (∀ f n c, HasBound f n c → HasBound (pull p f) n c) ∧
  (∀ f, pull p (diff f) = diff (pull p f)) ∧
  (∀ n f g, pull p (cup n f g) = cup n (pull p f) (pull p g)) ∧
  ∀ (U : Subgroup G) (V : Subgroup D) (h : ∀ x ∈ U, p x ∈ V) f,
    pull (inducedMap p U V h) (pull V.subtype f) = pull U.subtype (pull p f)

theorem contractive (p : G →* D) : Contractive p := by
  refine ⟨fun _ h => h.pull p,fun _ _ _ => pull_bound p,pull_diff p,pull_cup p,?_⟩
  intro U V h f
  rw [pull_comp,pull_comp]
  rfl

end ProfiniteFibres.Bounded
