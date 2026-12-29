module

public import Proofs.FourBase

@[expose] public section
open Equiv Finset
namespace ProductVolume.Singular.Four
noncomputable section
open Chain

variable {G : Path 6 6 10 → ℝ} {T D : ℝ} (h : Pyramid G T D)

include h
set_option maxHeartbeats 650000

theorem rename0 : G ![A2, B2, C0, E0, E1, E2, F2, F3, F4, F5] = G ![A2, B2, E0, D1, E1, E2, F2, F3, F4, F5] := by
  rw [rev (h.base 0 1 (by decide) _),
    rev (h.col 0 1 (by decide) _),
    rev (h.alt 2 4 (by decide) _),
    rev (h.alt 3 4 (by decide) _),
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename1 : G ![A2, B2, C0, E0, D1, E2, F2, F3, F4, F5] = G ![A2, B2, C0, D1, E1, E2, F2, F3, F4, F5] := by
  rw [rev (h.base 0 1 (by decide) _),
    rev (h.col 0 1 (by decide) _),
    rev (h.alt 2 4 (by decide) _),
    rev (h.alt 3 4 (by decide) _),
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename2 : G ![A0, B0, F0, C1, E1, E2, E3, F3, F4, F5] = G ![A0, B0, F0, E1, D2, E2, E3, F3, F4, F5] := by
  rw [rev (h.base 0 1 (by decide) _),
    rev (h.col 1 2 (by decide) _),
    rev (h.alt 3 5 (by decide) _),
    rev (h.alt 4 5 (by decide) _),
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename3 : G ![A0, B0, F0, C1, E1, D2, E3, F3, F4, F5] = G ![A0, B0, F0, C1, D2, E2, E3, F3, F4, F5] := by
  rw [rev (h.base 0 1 (by decide) _),
    rev (h.col 1 2 (by decide) _),
    rev (h.alt 3 5 (by decide) _),
    rev (h.alt 4 5 (by decide) _),
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename4 : G ![A0, B0, F0, C1, E1, D2, E2, F3, F4, F5] = G ![A2, B2, C0, E0, D1, E1, F2, F3, F4, F5] := by
  rw [rev (h.col 0 2 (by decide) _),
    rev (h.col 1 0 (by decide) _),
    rev (h.alt 2 3 (by decide) _),
    rev (h.alt 3 4 (by decide) _),
    rev (h.alt 4 5 (by decide) _),
    rev (h.alt 5 6 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename5 : G ![A1, B1, C0, D0, D1, F1, E2, F3, F4, F5] = G ![A2, B2, C0, D1, E1, E2, F2, F3, F4, F5] := by
  rw [rev (h.base 0 1 (by decide) _),
    rev (h.base 0 2 (by decide) _),
    rev (h.col 0 1 (by decide) _),
    rev (h.col 0 2 (by decide) _),
    rev (h.alt 2 6 (by decide) _),
    rev (h.alt 3 6 (by decide) _),
    rev (h.alt 4 6 (by decide) _),
    rev (h.alt 5 6 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename6 : G ![A0, B0, C0, F0, D1, F2, E3, E4, F4, F5] = -G ![A1, B1, C0, D1, F1, E2, E3, F3, F4, F5] := by
  rw [rev (h.base 0 1 (by decide) _),
    rev (h.col 0 1 (by decide) _),
    rev (h.col 2 4 (by decide) _),
    rev (h.col 3 2 (by decide) _),
    rev (h.alt 2 4 (by decide) _),
    rev (h.alt 3 4 (by decide) _),
    rev (h.alt 5 6 (by decide) _),
    rev (h.alt 6 7 (by decide) _),
    rev (h.alt 7 8 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

theorem rename7 : G ![A0, B0, C0, F0, D1, D2, F2, E3, F4, F5] = G ![A1, B1, C0, D1, F1, E2, E3, F3, F4, F5] := by
  rw [rev (h.base 0 1 (by decide) _),
    rev (h.base 0 2 (by decide) _),
    rev (h.col 0 1 (by decide) _),
    rev (h.col 0 2 (by decide) _),
    rev (h.col 0 3 (by decide) _),
    rev (h.alt 2 7 (by decide) _),
    rev (h.alt 3 7 (by decide) _),
    rev (h.alt 4 7 (by decide) _),
    rev (h.alt 5 7 (by decide) _),
    rev (h.alt 6 7 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename8 : G ![A0, B0, C0, F0, D1, D2, F2, E3, E4, F5] = -G ![A0, B0, C0, F0, D1, D2, E3, E4, F4, F5] := by
  rw [rev (h.base 1 2 (by decide) _),
    rev (h.col 1 3 (by decide) _),
    rev (h.col 2 4 (by decide) _),
    rev (h.alt 4 7 (by decide) _),
    rev (h.alt 5 8 (by decide) _),
    rev (h.alt 6 7 (by decide) _),
    rev (h.alt 7 8 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

theorem rename9 : G ![A0, B0, F0, C1, D1, F2, E3, E4, F4, F5] = G ![A1, B1, C0, D0, F1, E2, E3, F3, F4, F5] := by
  rw [rev (h.col 0 1 (by decide) _),
    rev (h.col 2 4 (by decide) _),
    rev (h.col 3 2 (by decide) _),
    rev (h.alt 2 3 (by decide) _),
    rev (h.alt 3 4 (by decide) _),
    rev (h.alt 5 6 (by decide) _),
    rev (h.alt 6 7 (by decide) _),
    rev (h.alt 7 8 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename10 : G ![A0, B0, F0, C1, D1, D2, F2, E3, F4, F5] = G ![A0, B0, F0, C1, D2, E2, E3, F3, F4, F5] := by
  rw [rev (h.base 0 1 (by decide) _),
    rev (h.base 0 2 (by decide) _),
    rev (h.col 1 2 (by decide) _),
    rev (h.col 1 3 (by decide) _),
    rev (h.alt 3 7 (by decide) _),
    rev (h.alt 4 7 (by decide) _),
    rev (h.alt 5 7 (by decide) _),
    rev (h.alt 6 7 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename11 : G ![A0, B0, E0, E1, D2, D3, E3, E4, F4, F5] = -G ![A0, B0, F0, D1, D2, F2, E3, E4, F4, F5] := by
  rw [rev (h.base 2 3 (by decide) _),
    rev (h.col 1 5 (by decide) _),
    rev (h.col 2 1 (by decide) _),
    rev (h.col 3 2 (by decide) _),
    rev (h.alt 3 4 (by decide) _),
    rev (h.alt 4 5 (by decide) _),
    rev (h.alt 5 6 (by decide) _),
    rev (h.alt 6 9 (by decide) _),
    rev (h.alt 7 8 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

theorem rename12 : G ![A0, B0, E0, C1, E1, D2, E3, E4, F4, F5] = G ![A0, B0, F0, C1, D2, F2, E3, E4, F4, F5] := by
  rw [rev (h.base 0 1 (by decide) _),
    rev (h.base 2 3 (by decide) _),
    rev (h.col 1 2 (by decide) _),
    rev (h.col 3 5 (by decide) _),
    rev (h.alt 3 5 (by decide) _),
    rev (h.alt 4 5 (by decide) _),
    rev (h.alt 6 9 (by decide) _),
    rev (h.alt 7 8 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename13 : G ![A0, B0, E0, C1, E1, D2, D3, E3, F4, F5] = -G ![A0, B0, E0, C1, E1, D2, D3, E4, F4, F5] := by
  rw [rev (h.base 1 3 (by decide) _),
    rev (h.col 2 5 (by decide) _),
    rev (h.col 3 4 (by decide) _),
    rev (h.alt 5 9 (by decide) _),
    rev (h.alt 6 8 (by decide) _),
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

theorem rename14 : G ![A0, B0, E0, C1, E1, D2, D3, E3, E4, F5] = -G ![A0, B0, F0, C1, D2, F2, E3, E4, F4, F5] := by
  rw [rev (h.base 0 1 (by decide) _),
    rev (h.base 0 2 (by decide) _),
    rev (h.base 0 3 (by decide) _),
    rev (h.col 1 2 (by decide) _),
    rev (h.col 1 3 (by decide) _),
    rev (h.col 1 4 (by decide) _),
    rev (h.col 1 5 (by decide) _),
    rev (h.alt 3 9 (by decide) _),
    rev (h.alt 4 9 (by decide) _),
    rev (h.alt 5 9 (by decide) _),
    rev (h.alt 6 9 (by decide) _),
    rev (h.alt 7 9 (by decide) _),
    rev (h.alt 8 9 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

theorem rename15 : G ![A4, B4, C4, E0, F1, D2, D4, E3, E4, F5] = -G ![A4, B4, C4, E0, F1, D2, D4, E3, F4, F5] := by
  rw [rev (h.base 2 3 (by decide) _),
    rev (h.col 0 1 (by decide) _),
    rev (h.col 3 5 (by decide) _),
    rev (h.alt 3 4 (by decide) _),
    rev (h.alt 7 9 (by decide) _),
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

theorem rename16 : G ![A4, B4, D0, D4, E1, F2, E3, E4, F4, F5] = G ![A4, B4, E0, F1, D2, D4, E3, E4, F4, F5] := by
  rw [rev (h.col 0 2 (by decide) _),
    rev (h.col 1 0 (by decide) _),
    rev (h.alt 2 4 (by decide) _),
    rev (h.alt 3 5 (by decide) _),
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename17 : G ![A4, B4, C0, D4, E1, F2, E3, E4, F4, F5] = G ![A4, B4, C4, E0, F1, D2, E3, E4, F4, F5] := by
  rw [rev (h.base 0 1 (by decide) _),
    rev (h.col 0 2 (by decide) _),
    rev (h.col 1 0 (by decide) _),
    rev (h.alt 2 3 (by decide) _),
    rev (h.alt 3 4 (by decide) _),
    rev (h.alt 4 5 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename18 : G ![A4, B4, C0, D0, D4, E1, F2, E3, F4, F5] = G ![A1, B1, C0, D0, D1, F1, E2, E3, F4, F5] := by
  rw [rev (h.col 1 2 (by decide) _),
    rev (h.col 1 4 (by decide) _),
    rev (h.alt 5 8 (by decide) _),
    rev (h.alt 6 8 (by decide) _),
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename19 : G ![A4, B4, C0, D0, D4, E1, F2, E3, E4, F5] = -G ![A1, B1, C0, D0, D1, F1, E2, E3, F4, F5] := by
  rw [rev (h.base 2 3 (by decide) _),
    rev (h.col 1 4 (by decide) _),
    rev (h.col 3 5 (by decide) _),
    rev (h.alt 5 8 (by decide) _),
    rev (h.alt 7 9 (by decide) _),
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

theorem rename20 : G ![A4, B4, C4, D0, F1, E2, E3, E4, F4, F5] = G ![A4, B4, C4, E0, F1, D2, E3, E4, F4, F5] := by
  rw [rev (h.col 0 2 (by decide) _),
    rev (h.alt 3 5 (by decide) _),
    neg_neg]
  congr 1
  decide

theorem rename21 : G ![A4, B4, C4, D0, D1, E2, E3, E4, F4, F5] = G ![A4, B4, C4, E0, F1, D2, D4, E3, F4, F5] := by
  rw [rev (h.base 1 2 (by decide) _),
    rev (h.base 1 3 (by decide) _),
    rev (h.col 1 3 (by decide) _),
    rev (h.col 2 5 (by decide) _),
    rev (h.alt 4 6 (by decide) _),
    rev (h.alt 5 9 (by decide) _),
    rev (h.alt 6 8 (by decide) _),
    rev (h.alt 7 8 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename22 : G ![A4, B4, C4, D0, D1, F1, E2, E3, F4, F5] = G ![A0, B0, C0, F0, D1, D2, E3, E4, F4, F5] := by
  rw [rev (h.base 1 2 (by decide) _),
    rev (h.col 0 3 (by decide) _),
    rev (h.col 1 4 (by decide) _),
    rev (h.col 0 1 (by decide) _),
    rev (h.alt 3 8 (by decide) _),
    rev (h.alt 4 7 (by decide) _),
    rev (h.alt 5 6 (by decide) _),
    rev (h.alt 6 8 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename23 : G ![A4, B4, C0, D0, F1, E2, E3, E4, F4, F5] = G ![A4, B4, C0, D0, E1, F2, E3, E4, F4, F5] := by
  rw [rev (h.col 1 2 (by decide) _),
    rev (h.alt 4 5 (by decide) _),
    neg_neg]
  congr 1
  decide

theorem rename24 : G ![A4, B4, C0, D0, D1, F1, E2, E3, F4, F5] = G ![A0, B0, F0, C1, D1, D2, F2, E3, E4, F5] := by
  rw [rev (h.col 0 1 (by decide) _),
    rev (h.col 0 2 (by decide) _),
    rev (h.col 0 4 (by decide) _),
    rev (h.alt 2 8 (by decide) _),
    rev (h.alt 3 8 (by decide) _),
    rev (h.alt 4 8 (by decide) _),
    rev (h.alt 5 8 (by decide) _),
    rev (h.alt 6 8 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename25 : G ![A3, B3, E0, D1, D2, E2, E3, F3, F4, F5] = G ![A4, B4, D0, D1, F1, E2, E3, E4, F4, F5] := by
  rw [rev (h.base 2 3 (by decide) _),
    rev (h.col 0 5 (by decide) _),
    rev (h.col 1 0 (by decide) _),
    rev (h.col 2 1 (by decide) _),
    rev (h.col 3 4 (by decide) _),
    rev (h.alt 2 3 (by decide) _),
    rev (h.alt 3 4 (by decide) _),
    rev (h.alt 4 5 (by decide) _),
    rev (h.alt 5 9 (by decide) _),
    rev (h.alt 6 8 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename26 : G ![A3, B3, C0, E0, D1, E2, E3, F3, F4, F5] = -G ![A4, B4, C0, D1, F1, E2, E3, E4, F4, F5] := by
  rw [rev (h.base 0 1 (by decide) _),
    rev (h.base 2 3 (by decide) _),
    rev (h.col 0 1 (by decide) _),
    rev (h.col 2 5 (by decide) _),
    rev (h.col 3 4 (by decide) _),
    rev (h.alt 2 4 (by decide) _),
    rev (h.alt 3 4 (by decide) _),
    rev (h.alt 5 9 (by decide) _),
    rev (h.alt 6 8 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

theorem rename27 : G ![A3, B3, C0, E0, D1, D2, E3, F3, F4, F5] = -G ![A1, B1, C0, D0, D1, F1, E2, E3, F4, F5] := by
  rw [rev (h.base 1 2 (by decide) _),
    rev (h.col 1 2 (by decide) _),
    rev (h.col 1 3 (by decide) _),
    rev (h.alt 4 6 (by decide) _),
    rev (h.alt 5 7 (by decide) _),
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

theorem rename28 : G ![A3, B3, C0, E0, D1, D2, E2, F3, F4, F5] = G ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F5] := by
  rw [rev (h.base 1 3 (by decide) _),
    rev (h.base 2 1 (by decide) _),
    rev (h.col 1 5 (by decide) _),
    rev (h.col 2 1 (by decide) _),
    rev (h.col 3 4 (by decide) _),
    rev (h.alt 4 6 (by decide) _),
    rev (h.alt 6 9 (by decide) _),
    rev (h.alt 7 8 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename29 : G ![A3, B3, C0, E0, D1, D2, E2, E3, F4, F5] = -G ![A0, B0, E0, C1, E1, D2, D3, E4, F4, F5] := by
  rw [rev (h.base 1 3 (by decide) _),
    rev (h.col 0 1 (by decide) _),
    rev (h.col 0 5 (by decide) _),
    rev (h.col 2 4 (by decide) _),
    rev (h.col 3 0 (by decide) _),
    rev (h.alt 2 7 (by decide) _),
    rev (h.alt 3 7 (by decide) _),
    rev (h.alt 4 7 (by decide) _),
    rev (h.alt 5 8 (by decide) _),
    rev (h.alt 6 9 (by decide) _),
    rev (h.alt 7 9 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

theorem rename30 : G ![A0, B0, F0, C1, D1, D2, D3, E3, F4, F5] = -G ![A0, B0, F0, C1, E1, D2, E2, E3, F4, F5] := by
  rw [rev (h.base 1 2 (by decide) _),
    rev (h.col 2 3 (by decide) _),
    rev (h.alt 5 7 (by decide) _),
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

theorem rename31 : G ![A0, B0, D0, D1, D2, E2, E3, F3, F4, F5] = G ![A0, B0, F0, D1, D2, D3, E3, E4, F4, F5] := by
  rw [rev (h.base 1 3 (by decide) _),
    rev (h.col 1 5 (by decide) _),
    rev (h.col 2 4 (by decide) _),
    rev (h.alt 3 9 (by decide) _),
    rev (h.alt 4 8 (by decide) _),
    rev (h.alt 5 7 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename32 : G ![A0, B0, D0, C1, D1, E2, E3, F3, F4, F5] = -G ![A1, B1, C0, D0, D1, E2, E3, F3, F4, F5] := by
  rw [rev (h.col 0 1 (by decide) _),
    rev (h.alt 2 3 (by decide) _),
    rev (h.alt 3 4 (by decide) _),
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

theorem rename33 : G ![A0, B0, D0, C1, D1, D2, E3, F3, F4, F5] = G ![A0, B0, F0, C1, D1, D2, D3, E4, F4, F5] := by
  rw [rev (h.base 0 2 (by decide) _),
    rev (h.base 1 3 (by decide) _),
    rev (h.col 1 4 (by decide) _),
    rev (h.col 2 5 (by decide) _),
    rev (h.col 3 1 (by decide) _),
    rev (h.alt 3 6 (by decide) _),
    rev (h.alt 4 7 (by decide) _),
    rev (h.alt 5 9 (by decide) _),
    rev (h.alt 6 8 (by decide) _),
    rev (h.alt 7 8 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename34 : G ![A0, B0, D0, C1, D1, D2, E2, F3, F4, F5] = G ![A2, B2, C0, E0, D1, E1, E2, F3, F4, F5] := by
  rw [rev (h.base 1 2 (by decide) _),
    rev (h.col 0 2 (by decide) _),
    rev (h.col 1 0 (by decide) _),
    rev (h.alt 2 3 (by decide) _),
    rev (h.alt 3 4 (by decide) _),
    rev (h.alt 4 6 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename35 : G ![A0, B0, D0, C1, D1, D2, E2, E3, F4, F5] = G ![A0, B0, E0, C1, E1, D2, D3, E4, F4, F5] := by
  rw [rev (h.base 1 2 (by decide) _),
    rev (h.base 1 3 (by decide) _),
    rev (h.col 2 4 (by decide) _),
    rev (h.col 3 5 (by decide) _),
    rev (h.alt 5 8 (by decide) _),
    rev (h.alt 6 9 (by decide) _),
    rev (h.alt 7 8 (by decide) _),
    rev (h.alt 8 9 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename36 : G ![A3, B3, C0, C1, D2, E2, E3, F3, F4, F5] = G ![A1, B1, C0, D0, D1, F1, E2, E3, F4, F5] := by
  rw [rev (h.base 0 2 (by decide) _),
    rev (h.base 1 0 (by decide) _),
    rev (h.col 0 2 (by decide) _),
    rev (h.col 1 3 (by decide) _),
    rev (h.alt 2 4 (by decide) _),
    rev (h.alt 3 5 (by decide) _),
    rev (h.alt 4 6 (by decide) _),
    rev (h.alt 5 7 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename37 : G ![A3, B3, C0, C1, D1, E2, E3, F3, F4, F5] = G ![A4, B4, C0, D0, D1, E2, E3, E4, F4, F5] := by
  rw [rev (h.base 0 1 (by decide) _),
    rev (h.base 2 3 (by decide) _),
    rev (h.col 0 1 (by decide) _),
    rev (h.col 2 5 (by decide) _),
    rev (h.col 3 4 (by decide) _),
    rev (h.alt 2 4 (by decide) _),
    rev (h.alt 5 9 (by decide) _),
    rev (h.alt 6 8 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename38 : G ![A3, B3, C0, C1, D1, D2, E3, F3, F4, F5] = -G ![A4, B4, C4, D0, D1, F1, E2, E3, E4, F5] := by
  rw [rev (h.base 0 3 (by decide) _),
    rev (h.base 2 0 (by decide) _),
    rev (h.col 0 5 (by decide) _),
    rev (h.col 2 0 (by decide) _),
    rev (h.col 3 4 (by decide) _),
    rev (h.alt 2 6 (by decide) _),
    rev (h.alt 3 5 (by decide) _),
    rev (h.alt 6 9 (by decide) _),
    rev (h.alt 7 8 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

theorem rename39 : G ![A3, B3, C0, C1, D1, D2, E2, F3, F4, F5] = -G ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F5] := by
  rw [rev (h.base 0 3 (by decide) _),
    rev (h.base 2 0 (by decide) _),
    rev (h.col 0 5 (by decide) _),
    rev (h.col 2 0 (by decide) _),
    rev (h.col 3 4 (by decide) _),
    rev (h.alt 2 6 (by decide) _),
    rev (h.alt 3 5 (by decide) _),
    rev (h.alt 6 9 (by decide) _),
    rev (h.alt 7 8 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

theorem rename40 : G ![A0, B0, D0, C1, D2, D3, E3, E4, F4, F5] = G ![A0, B0, F0, C1, D2, D3, E3, E4, F4, F5] := by
  rw [rev (h.base 1 3 (by decide) _),
    rev (h.col 2 5 (by decide) _),
    rev (h.col 3 4 (by decide) _),
    rev (h.alt 4 9 (by decide) _),
    rev (h.alt 5 8 (by decide) _),
    rev (h.alt 6 7 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename41 : G ![A0, B0, D0, C1, C2, D3, E3, E4, F4, F5] = -G ![A3, B3, C0, C1, D1, D2, E2, E3, F4, F5] := by
  rw [rev (h.base 0 3 (by decide) _),
    rev (h.base 1 2 (by decide) _),
    rev (h.col 0 3 (by decide) _),
    rev (h.col 1 4 (by decide) _),
    rev (h.col 2 5 (by decide) _),
    rev (h.col 0 2 (by decide) _),
    rev (h.alt 2 9 (by decide) _),
    rev (h.alt 3 8 (by decide) _),
    rev (h.alt 4 7 (by decide) _),
    rev (h.alt 5 6 (by decide) _),
    rev (h.alt 7 9 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

theorem rename42 : G ![A0, B0, D0, C1, C2, D2, D3, E4, F4, F5] = G ![A0, B0, F0, C1, D1, D2, E3, E4, F4, F5] := by
  rw [rev (h.base 0 2 (by decide) _),
    rev (h.base 1 3 (by decide) _),
    rev (h.col 1 3 (by decide) _),
    rev (h.col 2 4 (by decide) _),
    rev (h.col 1 5 (by decide) _),
    rev (h.col 2 1 (by decide) _),
    rev (h.alt 3 7 (by decide) _),
    rev (h.alt 4 8 (by decide) _),
    rev (h.alt 5 9 (by decide) _),
    rev (h.alt 6 7 (by decide) _),
    rev (h.alt 7 8 (by decide) _),
    rev (h.alt 8 9 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename43 : G ![A0, B0, D0, C1, C2, D2, D3, E3, F4, F5] = G ![A0, B0, E0, C1, E1, D2, D3, E4, F4, F5] := by
  rw [rev (h.base 0 3 (by decide) _),
    rev (h.base 1 2 (by decide) _),
    rev (h.base 1 0 (by decide) _),
    rev (h.col 1 5 (by decide) _),
    rev (h.col 2 4 (by decide) _),
    rev (h.col 3 1 (by decide) _),
    rev (h.alt 3 7 (by decide) _),
    rev (h.alt 4 6 (by decide) _),
    rev (h.alt 5 8 (by decide) _),
    rev (h.alt 6 9 (by decide) _),
    rev (h.alt 7 8 (by decide) _),
    rev (h.alt 8 9 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename44 : G ![A0, B0, D0, C1, C2, D2, D3, E3, E4, F5] = -G ![A0, B0, E0, C1, D2, D3, E3, E4, F4, F5] := by
  rw [rev (h.base 0 3 (by decide) _),
    rev (h.base 1 2 (by decide) _),
    rev (h.col 1 5 (by decide) _),
    rev (h.col 2 4 (by decide) _),
    rev (h.alt 3 9 (by decide) _),
    rev (h.alt 4 8 (by decide) _),
    rev (h.alt 5 7 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

theorem rename45 : G ![A0, B0, C0, C1, D2, F2, E3, E4, F4, F5] = -G ![A0, B0, F0, C1, D1, D2, D3, E3, E4, F5] := by
  rw [rev (h.base 0 3 (by decide) _),
    rev (h.base 1 0 (by decide) _),
    rev (h.col 1 5 (by decide) _),
    rev (h.col 2 1 (by decide) _),
    rev (h.col 3 4 (by decide) _),
    rev (h.alt 3 4 (by decide) _),
    rev (h.alt 4 5 (by decide) _),
    rev (h.alt 5 9 (by decide) _),
    rev (h.alt 6 8 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

theorem rename46 : G ![A0, B0, C0, C1, D1, F2, E3, E4, F4, F5] = G ![A1, B1, C0, D0, D1, E2, E3, F3, F4, F5] := by
  rw [rev (h.base 0 1 (by decide) _),
    rev (h.col 0 1 (by decide) _),
    rev (h.col 2 4 (by decide) _),
    rev (h.col 3 2 (by decide) _),
    rev (h.alt 2 4 (by decide) _),
    rev (h.alt 5 6 (by decide) _),
    rev (h.alt 6 7 (by decide) _),
    rev (h.alt 7 8 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename47 : G ![A0, B0, C0, C1, D1, D2, E3, E4, F4, F5] = -G ![A0, B0, D0, C1, C2, D2, E3, E4, F4, F5] := by
  rw [rev (h.base 0 1 (by decide) _),
    rev (h.col 1 2 (by decide) _),
    rev (h.alt 3 5 (by decide) _),
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

theorem rename48 : G ![A0, B0, C0, C1, D1, D2, F2, E3, F4, F5] = G ![A0, B0, D0, C1, D2, E2, E3, F3, F4, F5] := by
  rw [rev (h.base 0 1 (by decide) _),
    rev (h.base 0 2 (by decide) _),
    rev (h.col 1 2 (by decide) _),
    rev (h.col 1 3 (by decide) _),
    rev (h.alt 3 7 (by decide) _),
    rev (h.alt 4 7 (by decide) _),
    rev (h.alt 5 7 (by decide) _),
    rev (h.alt 6 7 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

theorem rename49 : G ![A0, B0, C0, C1, D1, D2, F2, E3, E4, F5] = -G ![A3, B3, C0, C1, D1, D2, E2, E3, F4, F5] := by
  rw [rev (h.base 0 2 (by decide) _),
    rev (h.base 0 3 (by decide) _),
    rev (h.col 0 3 (by decide) _),
    rev (h.col 1 2 (by decide) _),
    rev (h.col 0 5 (by decide) _),
    rev (h.alt 2 9 (by decide) _),
    rev (h.alt 3 6 (by decide) _),
    rev (h.alt 4 5 (by decide) _),
    rev (h.alt 7 9 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide


end
end ProductVolume.Singular.Four

