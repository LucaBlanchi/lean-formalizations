module

public import Proofs.ConvexLawDense
public import Proofs.ConvexLawTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace ConvexLaw
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B Z : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

variable {X : ℕ → (ℝ → ℝ) → ℝ} (H : Family M X)
include H

theorem Family.tail (q : Bool) (hm : 0 ≤ M) (h0 : ∀ t : ℝ, 0 < t →
    Tendsto (fun n => X n (remainder q 0 t)) atTop (𝓝 0)) :
    ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → Good M X (remainder q k t) := by
  have hc (k : ℕ) (h : ∀ t : ℝ, 0<t → Good M X (remainder q k t)) :
      ∀ t : ℝ, 0≤t → Good M X (remainder q k t) := by
    intro t ht
    rcases ht.eq_or_lt with rfl|ht'
    · apply H.close (tail_cont q k 0 le_rfl)
      intro ε he
      obtain ⟨u,hu,hu'⟩ := tail_small q k hm he
      exact ⟨_,h u hu,hu'⟩
    exact h t ht'
  intro k
  induction k with
  | zero => exact hc _ fun t ht => ⟨tail_cont _ _ _ ht.le,h0 t ht⟩
  | succ k ih =>
    apply hc
    intro t ht
    apply H.close (tail_cont _ _ _ ht.le)
    intro ε he
    refine ⟨_,H.scale (H.sub (ih 0 le_rfl) (ih t ht.le)) t⁻¹,fun x hx => ?_⟩
    rw [tail_step q k t x ht.le hx.1,inv_mul_cancel_left₀ ht.ne',sub_self,abs_zero]
    exact he.le

theorem Family.kernels (hm : 0 ≤ M)
    (h0 : ∀ t : ℝ, 0 < t → Tendsto (fun n => X n (kernel t)) atTop (𝓝 0))
    (hf : ContinuousOn f (Set.Icc (0:ℝ) M)) : Good M X f := by
  apply H.dense _ hf
  intro k
  have hh := H.tail false hm (fun t ht => by unfold remainder;simpa using h0 t ht) k 0 le_rfl
  unfold remainder at hh
  simpa [kernel] using hh

theorem Family.squares (hm : 0 ≤ M)
    (h0 : ∀ t : ℝ, 0 < t → Tendsto (fun n => X n (fun x => kernel t x^2)) atTop (𝓝 0))
    (hf : ContinuousOn f (Set.Icc (0:ℝ) M)) : Good M X f := by
  apply H.dense _ hf
  intro k
  have hh := H.tail true hm (fun t ht => by unfold remainder;simpa using h0 t ht) k 0 le_rfl
  have he : (fun x => ((k:ℝ)+1)⁻¹ * remainder true k 0 x) = fun x : ℝ => x^k := by
    funext x
    simp [remainder,kernel]
    field_simp
  rw [←he]
  exact H.scale hh _

end ConvexLaw

end ManovaMoments
