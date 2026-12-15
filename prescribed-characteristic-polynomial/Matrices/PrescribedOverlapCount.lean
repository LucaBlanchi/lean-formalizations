module

public import Matrices.PrescribedOverlap

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

def overlapCost (n : ℕ) :=
  Fintype.card (Set.Icc (-(((n : ℤ)+1)^2)) (((n : ℤ)+1)^2)) ^ (n*n)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem overlap_card (hn : Fintype.card ι = n) (x : Ambient ι) {α : Type*} [Fintype α]
    (η : α → GL ι ℚ) (hi : Function.Injective η)
    (hs : ∀ a,smallAmbient n (x * (ambientPrincipal ι (η a))⁻¹)) :
    Fintype.card α ≤ overlapCost n := by
  classical
  by_cases ha : Nonempty α
  · obtain ⟨b⟩ := ha
    have hc (a : α) (i j : ι) : ∃ z : ℤ, (z : ℚ) = (η b * (η a)⁻¹).val i j ∧
        |z| ≤ ((n : ℤ)+1)^2 :=
      smallAmbient_bound (hs b) (hs a) _ (by simp [_root_.mul_inv_rev, mul_assoc]) i j
    choose z hz hb using hc
    let B := ((n : ℤ)+1)^2
    let t : α → ι → ι → Set.Icc (-B) B := fun a i j => ⟨z a i j,abs_le.mp (hb a i j)⟩
    have ht : Function.Injective t := by
      intro a a' h
      have he : η b * (η a)⁻¹ = η b * (η a')⁻¹ := by
        apply Units.ext
        ext i j
        rw [← hz,← hz]
        exact congrArg Int.cast (congrArg Subtype.val (congrFun (congrFun h i) j))
      exact hi (inv_injective (mul_left_cancel he))
    simpa [overlapCost,B,Fintype.card_fun,hn,← pow_mul] using Fintype.card_le_of_injective t ht
  have he : IsEmpty α := not_nonempty_iff.mp ha
  simp

end
end Matrices.Prescribed
