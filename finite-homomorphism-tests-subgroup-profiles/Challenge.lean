module
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical
variable {I G H : Type} [Group G] [Group H]

def Same (x : I → G) (y : I → H) := ∀ w : FreeGroup I,
    FreeGroup.lift x w = 1 ↔ FreeGroup.lift y w = 1

abbrev Gen (I T : Type) [Group T] := {x : I → T // Function.Surjective (FreeGroup.lift x)}
abbrev Copies (T G : Type) [Group T] [Group G] := {P : Subgroup G // Nonempty (T ≃* P)}
abbrev Marked (I T G : Type) [Group T] [Group G] :=
  {x : I → G // Nonempty (T ≃* (FreeGroup.lift x).range)}

def Profiles (n : ℕ) (G H : Type) [Group G] [Group H] :=
  ∀ (T : Type) [Group T] [Finite T], Nonempty (Gen (Fin n) T) →
    Nat.card (Copies T G) = Nat.card (Copies T H)

def Witness (n l : ℕ) :=
  ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H),
    Fintype.card G = 2^l ∧ Fintype.card H = 2^l ∧ IsEmpty (G ≃* H) ∧
    Profiles n G H ∧ ∃ e : (Fin n → G) ≃ (Fin n → H), ∀ x, Same x (e x)

theorem tuplePair (l : ℕ) (h : 7 ≤ l) : Witness ((l-1)/2) l := by
  sorry

theorem lower (l k : ℕ) (h : 7 ≤ l) (hk : k < (l+1)/2) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H),
      Fintype.card G = 2^l ∧ Fintype.card H = 2^l ∧ IsEmpty (G ≃* H) ∧ Profiles k G H := by
  sorry

section
variable {U V : Type} [Group U] [Group V] [Finite U] [Finite V]
theorem upper (n : ℕ) (g : Nat.card U = 2^n) (h : Nat.card V = 2^n)
    (p : Profiles n U V) : Nonempty (U ≃* V) := by
  sorry

end
end TwoProfiles
