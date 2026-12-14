module

public import AiMath.QuantumRecoveryMatching

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib.Quantum PaperLib.QueryComplexity AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

/-- The good-event analysis may be conditional on a previous coarse estimate.
The normalized composite program is nevertheless constructed once, with its
fixed cap, before the unknown input or the promise is supplied. -/
theorem recovery_bind_approx_conditional {n T₁ T₂ : ℕ} [NeZero n]
    {X₁ X₂ W₁ : Type} [Fintype X₁] [Fintype W₁] [DecidableEq X₂]
    (A₁ : ReadoutAlgorithm n 2 W₁ X₁ T₁)
    (W₂ : X₁→Type) [∀a,Fintype (W₂ a)]
    (A₂ : ∀a,ReadoutAlgorithm n 2 (W₂ a) X₂ T₂)
    (Promise : Cube n→Prop) (Good : Cube n→X₁→Prop) (target : Cube n→X₂)
    (ε₁ ε₂ : ℝ) (hε₂ : 0≤ε₂)
    (hfirst : ∀x,Promise x → readoutMass A₁ x (fun a=>¬Good x a)≤ε₁)
    (hchild : ∀x a,Promise x → Good x a →
      readoutMass (A₂ a) x (fun b=>b≠target x)≤ε₂) :
    ∃ (W : Type) (_ : Fintype W) (B : ReadoutAlgorithm n 2 W X₂ (T₁+T₂)),
      ∀x,Promise x → readoutMass B x (fun b=>b≠target x)≤ε₁+ε₂ := by
  classical
  obtain ⟨W,hW,B,hB⟩:=readout_bind_mass_exists A₁ W₂ A₂
  refine ⟨W,hW,B,?_⟩
  intro x hx
  rw [hB x (fun b=>b≠target x)]
  have hnorm : (∑p,Complex.normSq ((A₁.finalState x).ofLp p))≤1 := by
    apply le_of_eq
    simp only [Complex.normSq_eq_norm_sq]
    rw [←EuclideanSpace.norm_sq_eq,A₁.norm_finalState]
    norm_num
  have hbad : (∑p∈Finset.univ.filter (fun p:Fin n×ZMod 2×W₁=>¬Good x (A₁.readout p)),
      Complex.normSq ((A₁.finalState x).ofLp p))≤ε₁ := by
    rw [Finset.sum_filter]
    exact hfirst x hx
  exact finite_error_mixture_bound
    (fun p:Fin n×ZMod 2×W₁=>Complex.normSq ((A₁.finalState x).ofLp p))
    (fun p=>readoutMass (A₂ (A₁.readout p)) x (fun b=>b≠target x))
    (fun p=>Good x (A₁.readout p))
    (fun p=>Complex.normSq_nonneg _) hnorm hε₂
    (by convert hbad using 1)
    (fun p hp=>hchild x (A₁.readout p) hx hp)
    (fun p _=>readoutMass_le_one (A₂ (A₁.readout p)) x _)

/-- A measured matching label is routed to its residual coordinates, cleaned
up, and postprocessed by adding one one-bit per removed colorful edge. Any
extra history or coin labels can be retained in X and ignored by `decode`.
The physical walk itself is an input to this composition lemma, not assumed
to have any analytic error bound outside the stated promise. -/
theorem matching_cleanup_after_readout {n T₁ : ℕ} {X W₁ : Type}
    [Fintype X] [Fintype W₁] (anchor : Fin n)
    (A₁ : ReadoutAlgorithm n 2 W₁ X T₁) (decode : X→Matching n)
    (J : ℕ) (h : ℝ) (hh : 0≤h)
    (Promise : Cube n→Prop) (Good : Cube n→X→Prop) (ε : ℝ)
    (hstruct : ∀x a,Good x a → matchingCleanupGood x (decode a) h)
    (hfirst : ∀x,Promise x → readoutMass A₁ x (fun a=>¬Good x a)≤ε) :
    ∃ (W : Type) (_ : Fintype W)
      (B : ReadoutAlgorithm n 2 W ℕ (T₁+Nat.ceil (recoveryCost J*(h+1)))),
      ∀x,Promise x → readoutMass B x (fun y=>y≠(colorSet x true).card)≤ε+(1/8:ℝ)^J := by
  classical
  letI : NeZero n := ⟨by have ha:=anchor.isLt; omega⟩
  choose W₂ hW₂ A₂ hA₂ using (fun a:X=>matching_cleanup_padded_fixed anchor J h hh (decode a))
  letI : ∀a,Fintype (W₂ a) := hW₂
  exact recovery_bind_approx_conditional A₁ W₂ A₂ Promise Good
    (fun x=>(colorSet x true).card) ε ((1/8:ℝ)^J) (by positivity) hfirst
    (fun x a hx hg=>hA₂ a x (hstruct x a hg))

#print axioms recovery_bind_approx_conditional
#print axioms matching_cleanup_after_readout
end AiMath.Quantum
