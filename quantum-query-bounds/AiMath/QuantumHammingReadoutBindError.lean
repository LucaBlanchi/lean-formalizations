module

public import AiMath.QuantumHammingReadoutBind
public import AiMath.QuantumHammingErrorMixing

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

/-- Classical readout composition with a good first-stage outcome. The
child algorithm is always normalized and budgeted, even on bad outcomes.
This does not pass a coherent quantum output between stages. -/
theorem readout_bind_error_exists {n T₁ T₂ : ℕ} [NeZero n]
    {X₁ X₂ W₁ : Type} [Fintype X₁] [Fintype W₁] [DecidableEq X₂]
    (A₁ : ReadoutAlgorithm n 2 W₁ X₁ T₁)
    (W₂ : X₁→Type) [∀a,Fintype (W₂ a)]
    (A₂ : ∀a,ReadoutAlgorithm n 2 (W₂ a) X₂ T₂)
    (Good : Cube n→X₁→Prop) (f : Cube n→X₂) (ε₁ ε₂ : ℝ) (hε₂ : 0≤ε₂)
    (hfirst : ∀x,readoutMass A₁ x (fun a=>¬Good x a)≤ε₁)
    (hchild : ∀x a,Good x a → readoutMass (A₂ a) x (fun b=>b≠f x)≤ε₂) :
    ∃ (W : Type) (_ : Fintype W) (B : ReadoutAlgorithm n 2 W X₂ (T₁+T₂)),
      ∀x,readoutMass B x (fun b=>b≠f x)≤ε₁+ε₂ := by
  classical
  obtain ⟨W,hW,B,hB⟩:=readout_bind_mass_exists A₁ W₂ A₂
  refine ⟨W,hW,B,fun x=>?_⟩
  rw [hB x (fun b=>b≠f x)]
  have hnorm : (∑g : Fin n×ZMod 2×W₁,Complex.normSq ((A₁.finalState x).ofLp g))≤1 := by
    apply le_of_eq
    simp only [Complex.normSq_eq_norm_sq]
    rw [←EuclideanSpace.norm_sq_eq,A₁.norm_finalState]
    norm_num
  have hbad : (∑g∈Finset.univ.filter (fun g : Fin n×ZMod 2×W₁=>¬Good x (A₁.readout g)),
      Complex.normSq ((A₁.finalState x).ofLp g))≤ε₁ := by
    rw [Finset.sum_filter]
    exact hfirst x
  exact finite_error_mixture_bound
    (fun g : Fin n×ZMod 2×W₁=>Complex.normSq ((A₁.finalState x).ofLp g))
    (fun g=>readoutMass (A₂ (A₁.readout g)) x (fun b=>b≠f x))
    (fun g=>Good x (A₁.readout g))
    (fun g=>Complex.normSq_nonneg _) hnorm hε₂ hbad
    (fun g hg=>hchild x (A₁.readout g) hg)
    (fun g _=>readoutMass_le_one (A₂ (A₁.readout g)) x (fun b=>b≠f x))

#print axioms readout_bind_error_exists
end AiMath.Quantum.Hamming
