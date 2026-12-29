module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Equiv Finset
namespace ProductVolume
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An alternating real cocycle of sup norm at most one on a simplex.
The entries are indexed by permutations; only the images of the slots in
`S` are read. Inserting a new vertex and moving it in turn to every slot
of the face gives the unsigned replacement form of the cocycle identity. -/
structure Face (S : Finset V) (f : Perm V → ℝ) : Prop where
  localize : ∀ σ τ : Perm V, (∀ i ∈ S, σ i = τ i) → f σ = f τ
  alt : ∀ (σ : Perm V) (i j : V), i ∈ S → j ∈ S → i ≠ j →
    f (σ * swap i j) = -f σ
  closed : ∀ (σ : Perm V) (j : V), j ∉ S → (∑ i ∈ S, f (σ * swap i j)) = f σ
  bound : ∀ σ : Perm V, |f σ| ≤ 1

/-- An oriented simplex, evaluated by the alternating Alexander–Whitney
product. Use face slot sets `S` and `insert r Sᶜ` for a pivot `r ∈ S`.
Ordering slots differently changes at most the sign. -/
def cup (f g : Perm V → ℝ) : ℝ :=
  (∑ σ : Perm V, f σ * ((Perm.sign σ : ℤ) * g σ)) / Fintype.card (Perm V)

/-- The parity-corrected denominator in the Euclidean estimate. -/
def weight (d : ℕ) := if d % 2 = 0 then d + 1 else d + 2

end
end ProductVolume
