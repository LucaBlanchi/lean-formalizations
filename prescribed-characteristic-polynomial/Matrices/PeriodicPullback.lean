module

public import Mathlib.Algebra.Group.Subgroup.Defs

@[expose] public section


namespace Matrices

/-- The image of the source lattice need only be contained in the
target lattice. Surjectivity on the lattices is unnecessary. -/
theorem periodic_pullback {E P α : Type*} [AddGroup E] [AddGroup P]
    {Γ : AddSubgroup E} {L : AddSubgroup P} (F : E →+ P)
    (hF : ∀ a ∈ Γ, F a ∈ L) (h : P → α)
    (hp : ∀ a ∈ L, ∀ u, h (a + u) = h u) (w : P) :
    ∀ a ∈ Γ, ∀ x, h (F (a + x) + w) = h (F x + w) := by
  intro a ha x
  rw [map_add, add_assoc, hp _ (hF a ha)]
end Matrices
