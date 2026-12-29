module

public import Proofs.MakePyramid

@[expose] public section
open Equiv Finset
namespace ProductVolume.Singular.Four
noncomputable section
open Chain

variable {G : Path 6 6 10 → ℝ} {T D : ℝ} (h : Pyramid G T D)

abbrev A0 : Fin 6 × Fin 6 := (0, 0)
abbrev A1 : Fin 6 × Fin 6 := (0, 1)
abbrev A2 : Fin 6 × Fin 6 := (0, 2)
abbrev A3 : Fin 6 × Fin 6 := (0, 3)
abbrev A4 : Fin 6 × Fin 6 := (0, 4)
abbrev A5 : Fin 6 × Fin 6 := (0, 5)
abbrev B0 : Fin 6 × Fin 6 := (1, 0)
abbrev B1 : Fin 6 × Fin 6 := (1, 1)
abbrev B2 : Fin 6 × Fin 6 := (1, 2)
abbrev B3 : Fin 6 × Fin 6 := (1, 3)
abbrev B4 : Fin 6 × Fin 6 := (1, 4)
abbrev B5 : Fin 6 × Fin 6 := (1, 5)
abbrev C0 : Fin 6 × Fin 6 := (2, 0)
abbrev C1 : Fin 6 × Fin 6 := (2, 1)
abbrev C2 : Fin 6 × Fin 6 := (2, 2)
abbrev C3 : Fin 6 × Fin 6 := (2, 3)
abbrev C4 : Fin 6 × Fin 6 := (2, 4)
abbrev C5 : Fin 6 × Fin 6 := (2, 5)
abbrev D0 : Fin 6 × Fin 6 := (3, 0)
abbrev D1 : Fin 6 × Fin 6 := (3, 1)
abbrev D2 : Fin 6 × Fin 6 := (3, 2)
abbrev D3 : Fin 6 × Fin 6 := (3, 3)
abbrev D4 : Fin 6 × Fin 6 := (3, 4)
abbrev D5 : Fin 6 × Fin 6 := (3, 5)
abbrev E0 : Fin 6 × Fin 6 := (4, 0)
abbrev E1 : Fin 6 × Fin 6 := (4, 1)
abbrev E2 : Fin 6 × Fin 6 := (4, 2)
abbrev E3 : Fin 6 × Fin 6 := (4, 3)
abbrev E4 : Fin 6 × Fin 6 := (4, 4)
abbrev E5 : Fin 6 × Fin 6 := (4, 5)
abbrev F0 : Fin 6 × Fin 6 := (5, 0)
abbrev F1 : Fin 6 × Fin 6 := (5, 1)
abbrev F2 : Fin 6 × Fin 6 := (5, 2)
abbrev F3 : Fin 6 × Fin 6 := (5, 3)
abbrev F4 : Fin 6 × Fin 6 := (5, 4)
abbrev F5 : Fin 6 × Fin 6 := (5, 5)

theorem expand11 (f : Fin 11 → ℝ) :
    (∑ i : Fin 11, (-1:ℝ)^i.val * f i) =
    f 0 - f 1 + f 2 - f 3 + f 4 - f 5 + f 6 - f 7 + f 8 - f 9 + f 10 := by
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ]
  norm_num; ring

theorem rev {x y : ℝ} (e : x = -y) : y = -x := by rw [e,neg_neg]

include h

theorem zero0 : G ![A0, B0, C0, C1, D1, D2, F2, E3, E4, F4] = 0 := h.absent 5 _ (by decide)
theorem zero1 : G ![A0, B0, C0, C1, D1, D2, F2, E4, F4, F5] = 0 := h.absent 3 _ (by decide)
theorem zero2 : G ![A0, B0, C0, F0, D1, D2, F2, E3, E4, F4] = 0 := h.absent 5 _ (by decide)
theorem zero3 : G ![A0, B0, C0, F0, D1, D2, F2, E4, F4, F5] = 0 := h.absent 3 _ (by decide)
theorem zero4 : G ![A0, B0, C0, F0, D2, F2, E3, E4, F4, F5] = 0 := h.absent 1 _ (by decide)
theorem zero5 : G ![A0, B0, D0, C1, C2, D2, D3, E3, E4, F4] = 0 := h.absent 5 _ (by decide)
theorem zero6 : G ![A0, B0, D0, C1, D1, D2, E2, E3, F3, F4] = 0 := h.absent 5 _ (by decide)
theorem zero7 : G ![A0, B0, D0, C1, D1, D2, E2, E3, F3, F5] = 0 := h.absent 4 _ (by decide)
theorem zero8 : G ![A0, B0, D0, C2, D2, D3, E3, E4, F4, F5] = 0 := h.absent 1 _ (by decide)
theorem zero9 : G ![A0, B0, E0, C1, E1, D2, D3, E3, E4, F4] = 0 := h.absent 5 _ (by decide)
theorem zero10 : G ![A0, B0, E0, C1, E1, D3, E3, E4, F4, F5] = 0 := h.absent 2 _ (by decide)
theorem zero11 : G ![A0, B0, F0, C1, D1, D2, D3, E3, E4, F4] = 0 := h.absent 5 _ (by decide)
theorem zero12 : G ![A0, B0, F0, C1, D1, D2, F2, E3, E4, F4] = 0 := h.absent 5 _ (by decide)
theorem zero13 : G ![A0, B0, F0, C1, D1, D2, F2, E4, F4, F5] = 0 := h.absent 3 _ (by decide)
theorem zero14 : G ![A0, B0, F0, C1, D1, D3, E3, E4, F4, F5] = 0 := h.absent 2 _ (by decide)
theorem zero15 : G ![A0, B0, F0, C1, E1, D2, E2, E3, F3, F4] = 0 := h.absent 5 _ (by decide)
theorem zero16 : G ![A0, B0, F0, C1, E1, D2, E2, E3, F3, F5] = 0 := h.absent 4 _ (by decide)
theorem zero17 : G ![A1, B1, C0, D0, D1, F1, E2, E3, F3, F4] = 0 := h.absent 5 _ (by decide)
theorem zero18 : G ![A1, B1, C0, D0, D1, F1, E2, E3, F3, F5] = 0 := h.absent 4 _ (by decide)
theorem zero19 : G ![A1, B1, C0, D0, D1, F1, E3, F3, F4, F5] = 0 := h.absent 2 _ (by decide)
theorem zero20 : G ![A2, B2, C0, E0, D1, E1, E2, F2, F3, F4] = 0 := h.absent 5 _ (by decide)
theorem zero21 : G ![A2, B2, C0, E0, D1, E1, E2, F2, F3, F5] = 0 := h.absent 4 _ (by decide)
theorem zero22 : G ![A2, B2, C0, E0, D1, E1, E2, F2, F4, F5] = 0 := h.absent 3 _ (by decide)
theorem zero23 : G ![A3, B3, C0, C1, D1, D2, E2, E3, F3, F4] = 0 := h.absent 5 _ (by decide)
theorem zero24 : G ![A3, B3, C0, C1, D1, D2, E2, E3, F3, F5] = 0 := h.absent 4 _ (by decide)
theorem zero25 : G ![A3, B3, C0, E0, D1, D2, E2, E3, F3, F4] = 0 := h.absent 5 _ (by decide)
theorem zero26 : G ![A3, B3, C0, E0, D1, D2, E2, E3, F3, F5] = 0 := h.absent 4 _ (by decide)
theorem zero27 : G ![A3, B3, C0, E0, D2, E2, E3, F3, F4, F5] = 0 := h.absent 1 _ (by decide)
theorem zero28 : G ![A3, B3, C1, D1, D2, E2, E3, F3, F4, F5] = 0 := h.absent 0 _ (by decide)
theorem zero29 : G ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F4] = 0 := h.absent 5 _ (by decide)
theorem zero30 : G ![A4, B4, C0, D0, D1, F1, E2, E4, F4, F5] = 0 := h.absent 3 _ (by decide)
theorem zero31 : G ![A4, B4, C0, D0, D1, F1, E3, E4, F4, F5] = 0 := h.absent 2 _ (by decide)
theorem zero32 : G ![A4, B4, C0, D0, D4, E1, E3, E4, F4, F5] = 0 := h.absent 2 _ (by decide)
theorem zero33 : G ![A4, B4, C0, D0, D4, E1, F2, E3, E4, F4] = 0 := h.absent 5 _ (by decide)
theorem zero34 : G ![A4, B4, C0, D0, D4, E1, F2, E4, F4, F5] = 0 := h.absent 3 _ (by decide)
theorem zero35 : G ![A4, B4, C0, D0, D4, F2, E3, E4, F4, F5] = 0 := h.absent 1 _ (by decide)
theorem zero36 : G ![A4, B4, C4, D0, D1, F1, E2, E3, E4, F4] = 0 := h.absent 5 _ (by decide)
theorem zero37 : G ![A4, B4, C4, D0, D1, F1, E2, E4, F4, F5] = 0 := h.absent 3 _ (by decide)
theorem zero38 : G ![A4, B4, C4, D0, D1, F1, E3, E4, F4, F5] = 0 := h.absent 2 _ (by decide)
theorem zero39 : G ![A4, B4, C4, D1, F1, E2, E3, E4, F4, F5] = 0 := h.absent 0 _ (by decide)
theorem zero40 : G ![A4, B4, C4, E0, D2, D4, E3, E4, F4, F5] = 0 := h.absent 1 _ (by decide)
theorem zero41 : G ![A4, B4, C4, E0, F1, D2, D4, E3, E4, F4] = 0 := h.absent 5 _ (by decide)
theorem zero42 : G ![A4, B4, C4, E0, F1, D2, D4, E4, F4, F5] = 0 := h.absent 3 _ (by decide)
theorem zero43 : G ![A4, B4, C4, E0, F1, D4, E3, E4, F4, F5] = 0 := h.absent 2 _ (by decide)
theorem zero44 : G ![A4, B4, C4, F1, D2, D4, E3, E4, F4, F5] = 0 := h.absent 0 _ (by decide)

end
end ProductVolume.Singular.Four

