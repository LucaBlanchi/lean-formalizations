module

public import Proofs.HaarUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Haar
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : Submodule ℝ E} {x y z u v : E} {a b c d t r s L γ p η : ℝ}

theorem diagonalize {X : ℕ → Type} (P Q : ∀ i, X i → Prop) (f : ∀ i, X i → ℝ)
    (hp : ∀ i, ∃ x, P i x) (hf : ∀ i x, 0 ≤ f i x)
    (h : ∀ t : ℝ, 0<t → ∀ᶠ i in atTop, ∃ x, P i x ∧ f i x ≤ t ∧ Q i x) :
    ∃ x : ∀ i, X i, (∀ i, P i (x i)) ∧ Tendsto (fun i => f i (x i)) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, Q i (x i) := by
  classical
  let d := fun j : ℕ => 1/((j:ℝ)+1)
  let R := fun i j => ∃ x, P i x ∧ f i x ≤ d j ∧ Q i x
  let J := fun i => Nat.findGreatest (R i) i
  have hh (j) : ∀ᶠ i in atTop, R i j := h _ (by unfold d;positivity)
  have ht : Tendsto J atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [hh j,eventually_ge_atTop j] with i hi hi'
    exact Nat.le_findGreatest hi' hi
  have hv : ∀ᶠ i in atTop, R i (J i) := by
    filter_upwards [hh 0] with i hi
    exact Nat.findGreatest_spec (Nat.zero_le i) hi
  have hw (i) : ∃ x, P i x ∧ (R i (J i) → f i x ≤ d (J i) ∧ Q i x) := by
    by_cases hr : R i (J i)
    · obtain ⟨x,hx,hx'⟩ := hr
      exact ⟨x,hx,fun _ => hx'⟩
    obtain ⟨x,hx⟩ := hp i
    exact ⟨x,hx,fun he => False.elim (hr he)⟩
  choose x hx hx' using hw
  refine ⟨x,hx,?_,hv.mono (fun i hi => (hx' i hi).2)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_one_div_add_atTop_nhds_zero_nat.comp ht)
    (Eventually.of_forall fun i => hf i _) (hv.mono fun i hi => (hx' i hi).1)


end Haar

end ManovaMoments
