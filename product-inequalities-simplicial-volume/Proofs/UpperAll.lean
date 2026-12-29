module

public import Proofs.ThreeSaving
public import Proofs.FourSaving

@[expose] public section
namespace ProductVolume.Singular
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p q : ℕ}

/-- A uniform improvement of the shuffle estimate, including the
strengthenings in bidegrees (2,q) and (3,q). -/
theorem improved (hp : 2 ≤ p) (h4 : p ≤ 4) (hq : p ≤ q) (ne : p ≠ 4 ∨ q ≠ 4)
    (a : Hom X p) (b : Hom Y q) :
    ‖times (by omega) a b‖ ≤
      (((p+q).choose p : ℝ) - (if p = 2 then 3/2 else if p = 3 then 1 else 1/48)) * ‖a‖ * ‖b‖ := by
  rcases (show p = 2 ∨ p = 3 ∨ p = 4 by omega) with rfl|rfl|rfl
  · obtain ⟨k,rfl⟩ : ∃ k, q = k+2 := ⟨q-2,by omega⟩
    exact upper_two a b
  · obtain ⟨k,rfl⟩ : ∃ k, q = k+3 := ⟨q-3,by omega⟩
    exact upper_three a b
  · obtain ⟨k,rfl⟩ : ∃ k, q = k+5 := ⟨q-5,by omega⟩
    exact upper_four a b

end
end ProductVolume.Singular
