module

public import Proofs.SquareNorm

@[expose] public section

namespace ProductVolume.Singular

noncomputable section

/-- Bounded cocycles in positive degree n. -/
abbrev BC (K : Family) (n : ℕ) := {f : Co K (n+1) // Closed f ∧ bounded f}

/-- Unreduced, i.e. we only identify cochains differing by the coboundary of an
actual bounded cochain. -/
def relation (K : Family) (n : ℕ) : Setoid (BC K n) where
  r x y := sameClass x.val y.val
  iseqv := ⟨fun _ => sameClass.refl _,fun h => sameClass.symm h,
    fun a b => sameClass.trans a b⟩

abbrev HB (K : Family) (n : ℕ) := Quotient (relation K n)
variable {K : Family} {n : ℕ}

theorem eq_norm {f g : Co K (n+1)} (e : sameClass f g) : classNorm f = classNorm g := by
  have E : bounds f = bounds g := by
    ext x
    exact ⟨fun ⟨u,h,v,b⟩ => ⟨u,h,v.trans e,b⟩,fun ⟨u,h,v,b⟩ => ⟨u,h,v.trans e.symm,b⟩⟩
  rw [classNorm,classNorm,E]

def supCost : HB K n → ℝ :=
  Quotient.lift (fun a : BC K n => classNorm a.val) fun _ _ h => eq_norm h

def square : HB K 2 → HB K 4 :=
  Quotient.lift (fun a : BC K 2 => Quotient.mk (relation K 4)
      ⟨internal a.val a.val,internal_closed a.property.1 a.property.1,
        bounded_internal a.property.2 a.property.2⟩)
    (fun a b e => Quotient.sound (sameClass.square e a.property.1 b.property.1
      a.property.2 b.property.2))

theorem cup_square (a : HB K 2) : supCost (square a) ≤ 5/12*(supCost a)^2 := by
  induction a using Quotient.inductionOn with
  | _ x => exact square_estimate x.property.1 x.property.2

end
end ProductVolume.Singular
