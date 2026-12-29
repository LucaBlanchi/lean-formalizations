module

public import Proofs

@[expose] public noncomputable section

namespace ProfiniteFibres

open Monoid CategoryTheory ProfiniteGrp ProfiniteCompletion

/-- Section 2. A finitely presented overgroup without finite quotients and with a marker. -/
theorem invisible_overgroup (G : Type) [Group G] [Group.IsFinitelyPresented G] :
    ∃ (K : Type) (_ : Group K) (_ : Group.IsFinitelyPresented K) (_ : Infinite K)
      (i : G →* K) (z : K), Function.Injective i ∧ z⁻¹ ≠ z ∧ Invisible K := by
  exact overgroup G

/-- Section 3. Rigidity of integral intertwiners on finite-index subgroups. -/
theorem rigid_action (Y : Type) [Finite Y] (hy : 3 ≤ Nat.card Y) :
    ∃ σ : FreeGroup Y →* MulAut Plane, Special σ ∧ Rigid σ := by
  exact representation Y hy

/-- Theorem A. Primitive recursive encoding of the word problem of any finite presentation. -/
theorem encode_words {n : ℕ} (S : Set (FreeGroup (Fin n))) [Finite S] :
    ∃ (Y : Type) (_ : Finite Y) (m : ℕ) (_ : Base Y ≃* FreeGroup (Fin m))
      (ρ : FreeGroup (Fin n) → Base Y →* MulAut RankFour),
      FiniteRecipe ρ ∧ Classifies (PresentedGroup.mk S) ρ ∧
      ∀ b : Base Y, ∀ p : RankFour, ∃ f : List (Fin n × Bool) → Code,
        Primrec f ∧ ∀ w, read4 (f w) = ρ (FreeGroup.mk w) b p := by
  exact effective S

end ProfiniteFibres
