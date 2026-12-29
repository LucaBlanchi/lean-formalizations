module

public import Proofs.FourRelations

@[expose] public section
open Equiv Finset
namespace ProductVolume.Singular.Four
noncomputable section
open Chain

variable {G : Path 6 6 10 → ℝ} {T D : ℝ} (h : Pyramid G T D)

include h

set_option maxHeartbeats 1800000 in
/-- The sixteen weighted tree relations. The total weight is 24, and
the mass of the remaining terms is 47. -/
theorem obstruction : D ≤ (1-1/48)*T := by
  have u0 := (abs_le.mp (h.bound ![A2, B2, E0, D1, E1, E2, F2, F3, F4, F5])).2
  have u2 := (abs_le.mp (h.bound ![A2, B2, C0, E0, D1, E1, F2, F3, F4, F5])).2
  have u4 := (abs_le.mp (h.bound ![A0, B0, C1, E1, D2, E2, E3, F3, F4, F5])).1
  have u5 := (abs_le.mp (h.bound ![A0, B0, F0, E1, D2, E2, E3, F3, F4, F5])).2
  have u8 := (abs_le.mp (h.bound ![A1, B1, D0, D1, F1, E2, E3, F3, F4, F5])).1
  have u10 := (abs_le.mp (h.bound ![A1, B1, C0, D0, F1, E2, E3, F3, F4, F5])).1
  have u13 := (abs_le.mp (h.bound ![A0, B0, F0, D1, D2, F2, E3, E4, F4, F5])).1
  have u16 := (abs_le.mp (h.bound ![A0, B0, C1, D1, D2, F2, E3, E4, F4, F5])).2
  have u20 := (abs_le.mp (h.bound ![A0, B0, C1, E1, D2, D3, E3, E4, F4, F5])).1
  have u23 := (abs_le.mp (h.bound ![A4, B4, E0, F1, D2, D4, E3, E4, F4, F5])).2
  have u26 := (abs_le.mp (h.bound ![A4, B4, C0, D0, E1, F2, E3, E4, F4, F5])).2
  have u27 := (abs_le.mp (h.bound ![A4, B4, D0, D1, F1, E2, E3, E4, F4, F5])).2
  have u31 := (abs_le.mp (h.bound ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F5])).1
  have u33 := (abs_le.mp (h.bound ![A0, B0, C1, D1, D2, D3, E3, E4, F4, F5])).1
  have u34 := (abs_le.mp (h.bound ![A0, B0, F0, D1, D2, D3, E3, E4, F4, F5])).2
  have u38 := (abs_le.mp (h.bound ![A0, B0, C1, D1, D2, E2, E3, F3, F4, F5])).1
  have u41 := (abs_le.mp (h.bound ![A0, B0, C1, C2, D2, D3, E3, E4, F4, F5])).2
  linarith only [relation0 h, relation1 h, relation2 h, relation3 h, relation4 h, relation5 h, relation6 h, relation7 h, relation8 h, relation9 h, relation10 h, relation11 h, relation12 h, relation13 h, relation14 h, relation15 h, u0, u2, u4, u5, u8, u10, u13, u16, u20, u23, u26, u27, u31, u33, u34, u38, u41]

end
end ProductVolume.Singular.Four


namespace ProductVolume.Singular
noncomputable section

theorem Pyramid.four {T D : ℝ} (q : ℕ) {G : Path 6 (q+6) (q+10) → ℝ} (h : Pyramid G T D) :
    D ≤ (1-1/48)*T := by
  induction q with
  | zero => exact Four.obstruction h
  | succ q ih => exact ih h.step

theorem upper_four {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {q : ℕ}
    (a : Hom X 4) (b : Hom Y (q+5)) :
    ‖times (by omega) a b‖ ≤ (((4+(q+5)).choose 4 : ℝ) - 1/48) * ‖a‖ * ‖b‖ := by
  refine pyramid_transfer a b (1/48) ?_ ?_
  · have E : (126:ℝ) ≤ ((4+(q+5)).choose 4 : ℝ) := by
      exact_mod_cast (show 126 ≤ (4+(q+5)).choose 4 from
        Nat.choose_le_choose 4 (show 9 ≤ 4+(q+5) by omega))
    linarith
  · rw [show 4+(q+5) = q+9 by omega]
    exact fun _ _ _ _ h => Pyramid.four q h

end
end ProductVolume.Singular
