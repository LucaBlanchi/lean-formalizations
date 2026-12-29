module
public import Proofs

@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical
theorem tuplePair (l : ℕ) (h : 7 ≤ l) : Witness ((l-1)/2) l := by
  exact binary l h

theorem lower (l k : ℕ) (h : 7 ≤ l) (hk : k < (l+1)/2) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H),
      Fintype.card G = 2^l ∧ Fintype.card H = 2^l ∧ IsEmpty (G ≃* H) ∧ Profiles k G H := by
  exact obstruction l k h hk

section
variable {U V : Type} [Group U] [Group V] [Finite U] [Finite V]
theorem upper (n : ℕ) (g : Nat.card U = 2^n) (h : Nat.card V = 2^n)
    (p : Profiles n U V) : Nonempty (U ≃* V) := by
  exact determined n g h p

end
end TwoProfiles
