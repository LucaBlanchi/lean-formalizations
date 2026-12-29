module

public import Proofs.FourRename

@[expose] public section
open Equiv Finset
namespace ProductVolume.Singular.Four
noncomputable section
open Chain

variable {G : Path 6 6 10 → ℝ} {T D : ℝ} (h : Pyramid G T D)

include h

private theorem root0 : D ≤ -G ![B2, C0, E0, D1, E1, E2, F2, F3, F4, F5] := by
  have E := h.lower (Cell.row (2 : Fin 6) (Cell.row (0 : Fin 6) (Cell.col (1 : Fin 3) (Cell.row (0 : Fin 5) (Cell.col (0 : Fin 2) (Cell.row (0 : Fin 4) (Cell.col (0 : Fin 1) (Cell.col (0 : Fin 1) (Cell.col (0 : Fin 1) Cell.start)))))))))
  rw [show reindexRows Fin.succ (newRow (2 : Fin 6) (newRow (0 : Fin 6) (fresh (1 : Fin 3) (newRow (0 : Fin 5) (fresh (0 : Fin 2) (newRow (0 : Fin 4) (fresh (0 : Fin 1) (fresh (0 : Fin 1) (fresh (0 : Fin 1) (fun _ => (0,0) : Path 1 1 1)))))))))) = ![B2, C0, E0, D1, E1, E2, F2, F3, F4, F5] by decide] at E
  norm_num at E
  exact E

private theorem apices0 : G ![A2, C0, E0, D1, E1, E2, F2, F3, F4, F5] = -G ![B2, C0, E0, D1, E1, E2, F2, F3, F4, F5] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

set_option maxHeartbeats 600000 in
theorem relation0 : 2*D ≤ 2 * G ![A2, B2, E0, D1, E1, E2, F2, F3, F4, F5] - 2 * G ![A2, B2, C0, D1, E1, E2, F2, F3, F4, F5] + G ![A2, B2, C0, E0, D1, E1, F2, F3, F4, F5] - G ![A2, B2, C0, E0, D1, E1, E2, F3, F4, F5] := by
  have E := h.closed ![A2, B2, C0, E0, D1, E1, E2, F2, F3, F4, F5]
  rw [expand11 (fun i => G (![A2, B2, C0, E0, D1, E1, E2, F2, F3, F4, F5] ∘ i.succAbove))] at E
  rw [show ![A2, B2, C0, E0, D1, E1, E2, F2, F3, F4, F5] ∘ (0 : Fin 11).succAbove = ![B2, C0, E0, D1, E1, E2, F2, F3, F4, F5] by decide,
      show ![A2, B2, C0, E0, D1, E1, E2, F2, F3, F4, F5] ∘ (1 : Fin 11).succAbove = ![A2, C0, E0, D1, E1, E2, F2, F3, F4, F5] by decide,
      show ![A2, B2, C0, E0, D1, E1, E2, F2, F3, F4, F5] ∘ (2 : Fin 11).succAbove = ![A2, B2, E0, D1, E1, E2, F2, F3, F4, F5] by decide,
      show ![A2, B2, C0, E0, D1, E1, E2, F2, F3, F4, F5] ∘ (3 : Fin 11).succAbove = ![A2, B2, C0, D1, E1, E2, F2, F3, F4, F5] by decide,
      show ![A2, B2, C0, E0, D1, E1, E2, F2, F3, F4, F5] ∘ (4 : Fin 11).succAbove = ![A2, B2, C0, E0, E1, E2, F2, F3, F4, F5] by decide,
      show ![A2, B2, C0, E0, D1, E1, E2, F2, F3, F4, F5] ∘ (5 : Fin 11).succAbove = ![A2, B2, C0, E0, D1, E2, F2, F3, F4, F5] by decide,
      show ![A2, B2, C0, E0, D1, E1, E2, F2, F3, F4, F5] ∘ (6 : Fin 11).succAbove = ![A2, B2, C0, E0, D1, E1, F2, F3, F4, F5] by decide,
      show ![A2, B2, C0, E0, D1, E1, E2, F2, F3, F4, F5] ∘ (7 : Fin 11).succAbove = ![A2, B2, C0, E0, D1, E1, E2, F3, F4, F5] by decide,
      show ![A2, B2, C0, E0, D1, E1, E2, F2, F3, F4, F5] ∘ (8 : Fin 11).succAbove = ![A2, B2, C0, E0, D1, E1, E2, F2, F4, F5] by decide,
      show ![A2, B2, C0, E0, D1, E1, E2, F2, F3, F4, F5] ∘ (9 : Fin 11).succAbove = ![A2, B2, C0, E0, D1, E1, E2, F2, F3, F5] by decide,
      show ![A2, B2, C0, E0, D1, E1, E2, F2, F3, F4, F5] ∘ (10 : Fin 11).succAbove = ![A2, B2, C0, E0, D1, E1, E2, F2, F3, F4] by decide] at E
  rw [apices0 h, zero20 h, zero21 h, zero22 h, rename1 h, rename0 h] at E
  linarith only [root0 h,E]

private theorem root1 : D ≤ G ![B0, F0, C1, E1, D2, E2, E3, F3, F4, F5] := by
  have E := h.lower (Cell.row (0 : Fin 6) (Cell.col (3 : Fin 4) (Cell.row (0 : Fin 5) (Cell.col (1 : Fin 3) (Cell.row (0 : Fin 4) (Cell.col (0 : Fin 2) (Cell.row (0 : Fin 3) (Cell.col (0 : Fin 1) (Cell.col (0 : Fin 1) Cell.start)))))))))
  rw [show reindexRows Fin.succ (newRow (0 : Fin 6) (fresh (3 : Fin 4) (newRow (0 : Fin 5) (fresh (1 : Fin 3) (newRow (0 : Fin 4) (fresh (0 : Fin 2) (newRow (0 : Fin 3) (fresh (0 : Fin 1) (fresh (0 : Fin 1) (fun _ => (0,0) : Path 1 1 1)))))))))) = ![B0, F0, C1, E1, D2, E2, E3, F3, F4, F5] by decide] at E
  norm_num at E
  exact E

private theorem apices1 : G ![A0, F0, C1, E1, D2, E2, E3, F3, F4, F5] = -G ![B0, F0, C1, E1, D2, E2, E3, F3, F4, F5] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

set_option maxHeartbeats 600000 in
theorem relation1 : 2*D ≤ - G ![A0, B0, C1, E1, D2, E2, E3, F3, F4, F5] + 2 * G ![A0, B0, F0, E1, D2, E2, E3, F3, F4, F5] - 2 * G ![A0, B0, F0, C1, D2, E2, E3, F3, F4, F5] + G ![A2, B2, C0, E0, D1, E1, F2, F3, F4, F5] - G ![A0, B0, F0, C1, E1, D2, E2, E3, F4, F5] := by
  have E := h.closed ![A0, B0, F0, C1, E1, D2, E2, E3, F3, F4, F5]
  rw [expand11 (fun i => G (![A0, B0, F0, C1, E1, D2, E2, E3, F3, F4, F5] ∘ i.succAbove))] at E
  rw [show ![A0, B0, F0, C1, E1, D2, E2, E3, F3, F4, F5] ∘ (0 : Fin 11).succAbove = ![B0, F0, C1, E1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A0, B0, F0, C1, E1, D2, E2, E3, F3, F4, F5] ∘ (1 : Fin 11).succAbove = ![A0, F0, C1, E1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A0, B0, F0, C1, E1, D2, E2, E3, F3, F4, F5] ∘ (2 : Fin 11).succAbove = ![A0, B0, C1, E1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A0, B0, F0, C1, E1, D2, E2, E3, F3, F4, F5] ∘ (3 : Fin 11).succAbove = ![A0, B0, F0, E1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A0, B0, F0, C1, E1, D2, E2, E3, F3, F4, F5] ∘ (4 : Fin 11).succAbove = ![A0, B0, F0, C1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A0, B0, F0, C1, E1, D2, E2, E3, F3, F4, F5] ∘ (5 : Fin 11).succAbove = ![A0, B0, F0, C1, E1, E2, E3, F3, F4, F5] by decide,
      show ![A0, B0, F0, C1, E1, D2, E2, E3, F3, F4, F5] ∘ (6 : Fin 11).succAbove = ![A0, B0, F0, C1, E1, D2, E3, F3, F4, F5] by decide,
      show ![A0, B0, F0, C1, E1, D2, E2, E3, F3, F4, F5] ∘ (7 : Fin 11).succAbove = ![A0, B0, F0, C1, E1, D2, E2, F3, F4, F5] by decide,
      show ![A0, B0, F0, C1, E1, D2, E2, E3, F3, F4, F5] ∘ (8 : Fin 11).succAbove = ![A0, B0, F0, C1, E1, D2, E2, E3, F4, F5] by decide,
      show ![A0, B0, F0, C1, E1, D2, E2, E3, F3, F4, F5] ∘ (9 : Fin 11).succAbove = ![A0, B0, F0, C1, E1, D2, E2, E3, F3, F5] by decide,
      show ![A0, B0, F0, C1, E1, D2, E2, E3, F3, F4, F5] ∘ (10 : Fin 11).succAbove = ![A0, B0, F0, C1, E1, D2, E2, E3, F3, F4] by decide] at E
  rw [apices1 h, zero15 h, zero16 h, rename4 h, rename3 h, rename2 h] at E
  linarith only [root1 h,E]

private theorem root2 : D ≤ G ![B1, C0, D0, D1, F1, E2, E3, F3, F4, F5] := by
  have E := h.lower (Cell.row (1 : Fin 6) (Cell.row (0 : Fin 6) (Cell.col (0 : Fin 3) (Cell.row (0 : Fin 5) (Cell.col (1 : Fin 2) (Cell.col (0 : Fin 2) (Cell.row (0 : Fin 3) (Cell.col (0 : Fin 1) (Cell.col (0 : Fin 1) Cell.start)))))))))
  rw [show reindexRows Fin.succ (newRow (1 : Fin 6) (newRow (0 : Fin 6) (fresh (0 : Fin 3) (newRow (0 : Fin 5) (fresh (1 : Fin 2) (fresh (0 : Fin 2) (newRow (0 : Fin 3) (fresh (0 : Fin 1) (fresh (0 : Fin 1) (fun _ => (0,0) : Path 1 1 1)))))))))) = ![B1, C0, D0, D1, F1, E2, E3, F3, F4, F5] by decide] at E
  norm_num at E
  exact E

private theorem apices2 : G ![A1, C0, D0, D1, F1, E2, E3, F3, F4, F5] = -G ![B1, C0, D0, D1, F1, E2, E3, F3, F4, F5] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

set_option maxHeartbeats 600000 in
theorem relation2 : 2*D ≤ - G ![A1, B1, D0, D1, F1, E2, E3, F3, F4, F5] + G ![A1, B1, C0, D1, F1, E2, E3, F3, F4, F5] - G ![A1, B1, C0, D0, F1, E2, E3, F3, F4, F5] + G ![A1, B1, C0, D0, D1, E2, E3, F3, F4, F5] + G ![A2, B2, C0, D1, E1, E2, F2, F3, F4, F5] - G ![A1, B1, C0, D0, D1, F1, E2, E3, F4, F5] := by
  have E := h.closed ![A1, B1, C0, D0, D1, F1, E2, E3, F3, F4, F5]
  rw [expand11 (fun i => G (![A1, B1, C0, D0, D1, F1, E2, E3, F3, F4, F5] ∘ i.succAbove))] at E
  rw [show ![A1, B1, C0, D0, D1, F1, E2, E3, F3, F4, F5] ∘ (0 : Fin 11).succAbove = ![B1, C0, D0, D1, F1, E2, E3, F3, F4, F5] by decide,
      show ![A1, B1, C0, D0, D1, F1, E2, E3, F3, F4, F5] ∘ (1 : Fin 11).succAbove = ![A1, C0, D0, D1, F1, E2, E3, F3, F4, F5] by decide,
      show ![A1, B1, C0, D0, D1, F1, E2, E3, F3, F4, F5] ∘ (2 : Fin 11).succAbove = ![A1, B1, D0, D1, F1, E2, E3, F3, F4, F5] by decide,
      show ![A1, B1, C0, D0, D1, F1, E2, E3, F3, F4, F5] ∘ (3 : Fin 11).succAbove = ![A1, B1, C0, D1, F1, E2, E3, F3, F4, F5] by decide,
      show ![A1, B1, C0, D0, D1, F1, E2, E3, F3, F4, F5] ∘ (4 : Fin 11).succAbove = ![A1, B1, C0, D0, F1, E2, E3, F3, F4, F5] by decide,
      show ![A1, B1, C0, D0, D1, F1, E2, E3, F3, F4, F5] ∘ (5 : Fin 11).succAbove = ![A1, B1, C0, D0, D1, E2, E3, F3, F4, F5] by decide,
      show ![A1, B1, C0, D0, D1, F1, E2, E3, F3, F4, F5] ∘ (6 : Fin 11).succAbove = ![A1, B1, C0, D0, D1, F1, E3, F3, F4, F5] by decide,
      show ![A1, B1, C0, D0, D1, F1, E2, E3, F3, F4, F5] ∘ (7 : Fin 11).succAbove = ![A1, B1, C0, D0, D1, F1, E2, F3, F4, F5] by decide,
      show ![A1, B1, C0, D0, D1, F1, E2, E3, F3, F4, F5] ∘ (8 : Fin 11).succAbove = ![A1, B1, C0, D0, D1, F1, E2, E3, F4, F5] by decide,
      show ![A1, B1, C0, D0, D1, F1, E2, E3, F3, F4, F5] ∘ (9 : Fin 11).succAbove = ![A1, B1, C0, D0, D1, F1, E2, E3, F3, F5] by decide,
      show ![A1, B1, C0, D0, D1, F1, E2, E3, F3, F4, F5] ∘ (10 : Fin 11).succAbove = ![A1, B1, C0, D0, D1, F1, E2, E3, F3, F4] by decide] at E
  rw [apices2 h, zero17 h, zero18 h, rename5 h, zero19 h] at E
  linarith only [root2 h,E]

private theorem root3 : D ≤ G ![B0, C0, F0, D1, D2, F2, E3, E4, F4, F5] := by
  have E := h.lower (Cell.row (0 : Fin 6) (Cell.row (0 : Fin 6) (Cell.col (2 : Fin 3) (Cell.col (0 : Fin 3) (Cell.row (0 : Fin 4) (Cell.col (1 : Fin 2) (Cell.col (0 : Fin 2) (Cell.row (0 : Fin 2) (Cell.col (0 : Fin 1) Cell.start)))))))))
  rw [show reindexRows Fin.succ (newRow (0 : Fin 6) (newRow (0 : Fin 6) (fresh (2 : Fin 3) (fresh (0 : Fin 3) (newRow (0 : Fin 4) (fresh (1 : Fin 2) (fresh (0 : Fin 2) (newRow (0 : Fin 2) (fresh (0 : Fin 1) (fun _ => (0,0) : Path 1 1 1)))))))))) = ![B0, C0, F0, D1, D2, F2, E3, E4, F4, F5] by decide] at E
  norm_num at E
  exact E

private theorem apices3 : G ![A0, C0, F0, D1, D2, F2, E3, E4, F4, F5] = -G ![B0, C0, F0, D1, D2, F2, E3, E4, F4, F5] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

set_option maxHeartbeats 600000 in
theorem relation3 : 2*D ≤ - G ![A0, B0, F0, D1, D2, F2, E3, E4, F4, F5] + G ![A0, B0, C0, D1, D2, F2, E3, E4, F4, F5] - 2 * G ![A1, B1, C0, D1, F1, E2, E3, F3, F4, F5] - 2 * G ![A0, B0, C0, F0, D1, D2, E3, E4, F4, F5] := by
  have E := h.closed ![A0, B0, C0, F0, D1, D2, F2, E3, E4, F4, F5]
  rw [expand11 (fun i => G (![A0, B0, C0, F0, D1, D2, F2, E3, E4, F4, F5] ∘ i.succAbove))] at E
  rw [show ![A0, B0, C0, F0, D1, D2, F2, E3, E4, F4, F5] ∘ (0 : Fin 11).succAbove = ![B0, C0, F0, D1, D2, F2, E3, E4, F4, F5] by decide,
      show ![A0, B0, C0, F0, D1, D2, F2, E3, E4, F4, F5] ∘ (1 : Fin 11).succAbove = ![A0, C0, F0, D1, D2, F2, E3, E4, F4, F5] by decide,
      show ![A0, B0, C0, F0, D1, D2, F2, E3, E4, F4, F5] ∘ (2 : Fin 11).succAbove = ![A0, B0, F0, D1, D2, F2, E3, E4, F4, F5] by decide,
      show ![A0, B0, C0, F0, D1, D2, F2, E3, E4, F4, F5] ∘ (3 : Fin 11).succAbove = ![A0, B0, C0, D1, D2, F2, E3, E4, F4, F5] by decide,
      show ![A0, B0, C0, F0, D1, D2, F2, E3, E4, F4, F5] ∘ (4 : Fin 11).succAbove = ![A0, B0, C0, F0, D2, F2, E3, E4, F4, F5] by decide,
      show ![A0, B0, C0, F0, D1, D2, F2, E3, E4, F4, F5] ∘ (5 : Fin 11).succAbove = ![A0, B0, C0, F0, D1, F2, E3, E4, F4, F5] by decide,
      show ![A0, B0, C0, F0, D1, D2, F2, E3, E4, F4, F5] ∘ (6 : Fin 11).succAbove = ![A0, B0, C0, F0, D1, D2, E3, E4, F4, F5] by decide,
      show ![A0, B0, C0, F0, D1, D2, F2, E3, E4, F4, F5] ∘ (7 : Fin 11).succAbove = ![A0, B0, C0, F0, D1, D2, F2, E4, F4, F5] by decide,
      show ![A0, B0, C0, F0, D1, D2, F2, E3, E4, F4, F5] ∘ (8 : Fin 11).succAbove = ![A0, B0, C0, F0, D1, D2, F2, E3, F4, F5] by decide,
      show ![A0, B0, C0, F0, D1, D2, F2, E3, E4, F4, F5] ∘ (9 : Fin 11).succAbove = ![A0, B0, C0, F0, D1, D2, F2, E3, E4, F5] by decide,
      show ![A0, B0, C0, F0, D1, D2, F2, E3, E4, F4, F5] ∘ (10 : Fin 11).succAbove = ![A0, B0, C0, F0, D1, D2, F2, E3, E4, F4] by decide] at E
  rw [apices3 h, zero2 h, rename8 h, rename7 h, zero3 h, rename6 h, zero4 h] at E
  linarith only [root3 h,E]

private theorem root4 : D ≤ -G ![B0, F0, C1, D1, D2, F2, E3, E4, F4, F5] := by
  have E := h.lower (Cell.row (0 : Fin 6) (Cell.col (3 : Fin 4) (Cell.row (0 : Fin 5) (Cell.col (0 : Fin 3) (Cell.row (0 : Fin 4) (Cell.col (1 : Fin 2) (Cell.col (0 : Fin 2) (Cell.row (0 : Fin 2) (Cell.col (0 : Fin 1) Cell.start)))))))))
  rw [show reindexRows Fin.succ (newRow (0 : Fin 6) (fresh (3 : Fin 4) (newRow (0 : Fin 5) (fresh (0 : Fin 3) (newRow (0 : Fin 4) (fresh (1 : Fin 2) (fresh (0 : Fin 2) (newRow (0 : Fin 2) (fresh (0 : Fin 1) (fun _ => (0,0) : Path 1 1 1)))))))))) = ![B0, F0, C1, D1, D2, F2, E3, E4, F4, F5] by decide] at E
  norm_num at E
  exact E

private theorem apices4 : G ![A0, F0, C1, D1, D2, F2, E3, E4, F4, F5] = -G ![B0, F0, C1, D1, D2, F2, E3, E4, F4, F5] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

set_option maxHeartbeats 600000 in
theorem relation4 : 2*D ≤ G ![A0, B0, C1, D1, D2, F2, E3, E4, F4, F5] - G ![A0, B0, F0, D1, D2, F2, E3, E4, F4, F5] + G ![A0, B0, F0, C1, D2, F2, E3, E4, F4, F5] - G ![A1, B1, C0, D0, F1, E2, E3, F3, F4, F5] + G ![A0, B0, F0, C1, D1, D2, E3, E4, F4, F5] + G ![A0, B0, F0, C1, D2, E2, E3, F3, F4, F5] - G ![A0, B0, F0, C1, D1, D2, F2, E3, E4, F5] := by
  have E := h.closed ![A0, B0, F0, C1, D1, D2, F2, E3, E4, F4, F5]
  rw [expand11 (fun i => G (![A0, B0, F0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ i.succAbove))] at E
  rw [show ![A0, B0, F0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (0 : Fin 11).succAbove = ![B0, F0, C1, D1, D2, F2, E3, E4, F4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (1 : Fin 11).succAbove = ![A0, F0, C1, D1, D2, F2, E3, E4, F4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (2 : Fin 11).succAbove = ![A0, B0, C1, D1, D2, F2, E3, E4, F4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (3 : Fin 11).succAbove = ![A0, B0, F0, D1, D2, F2, E3, E4, F4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (4 : Fin 11).succAbove = ![A0, B0, F0, C1, D2, F2, E3, E4, F4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (5 : Fin 11).succAbove = ![A0, B0, F0, C1, D1, F2, E3, E4, F4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (6 : Fin 11).succAbove = ![A0, B0, F0, C1, D1, D2, E3, E4, F4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (7 : Fin 11).succAbove = ![A0, B0, F0, C1, D1, D2, F2, E4, F4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (8 : Fin 11).succAbove = ![A0, B0, F0, C1, D1, D2, F2, E3, F4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (9 : Fin 11).succAbove = ![A0, B0, F0, C1, D1, D2, F2, E3, E4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (10 : Fin 11).succAbove = ![A0, B0, F0, C1, D1, D2, F2, E3, E4, F4] by decide] at E
  rw [apices4 h, zero12 h, rename10 h, zero13 h, rename9 h] at E
  linarith only [root4 h,E]

private theorem root5 : D ≤ G ![B0, E0, C1, E1, D2, D3, E3, E4, F4, F5] := by
  have E := h.lower (Cell.row (0 : Fin 6) (Cell.col (2 : Fin 4) (Cell.row (0 : Fin 5) (Cell.col (1 : Fin 3) (Cell.col (0 : Fin 3) (Cell.row (0 : Fin 3) (Cell.col (0 : Fin 2) (Cell.row (0 : Fin 2) (Cell.col (0 : Fin 1) Cell.start)))))))))
  rw [show reindexRows Fin.succ (newRow (0 : Fin 6) (fresh (2 : Fin 4) (newRow (0 : Fin 5) (fresh (1 : Fin 3) (fresh (0 : Fin 3) (newRow (0 : Fin 3) (fresh (0 : Fin 2) (newRow (0 : Fin 2) (fresh (0 : Fin 1) (fun _ => (0,0) : Path 1 1 1)))))))))) = ![B0, E0, C1, E1, D2, D3, E3, E4, F4, F5] by decide] at E
  norm_num at E
  exact E

private theorem apices5 : G ![A0, E0, C1, E1, D2, D3, E3, E4, F4, F5] = -G ![B0, E0, C1, E1, D2, D3, E3, E4, F4, F5] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

set_option maxHeartbeats 600000 in
theorem relation5 : 2*D ≤ - G ![A0, B0, C1, E1, D2, D3, E3, E4, F4, F5] - G ![A0, B0, F0, D1, D2, F2, E3, E4, F4, F5] - G ![A0, B0, E0, C1, D2, D3, E3, E4, F4, F5] - 2 * G ![A0, B0, F0, C1, D2, F2, E3, E4, F4, F5] + 2 * G ![A0, B0, E0, C1, E1, D2, D3, E4, F4, F5] := by
  have E := h.closed ![A0, B0, E0, C1, E1, D2, D3, E3, E4, F4, F5]
  rw [expand11 (fun i => G (![A0, B0, E0, C1, E1, D2, D3, E3, E4, F4, F5] ∘ i.succAbove))] at E
  rw [show ![A0, B0, E0, C1, E1, D2, D3, E3, E4, F4, F5] ∘ (0 : Fin 11).succAbove = ![B0, E0, C1, E1, D2, D3, E3, E4, F4, F5] by decide,
      show ![A0, B0, E0, C1, E1, D2, D3, E3, E4, F4, F5] ∘ (1 : Fin 11).succAbove = ![A0, E0, C1, E1, D2, D3, E3, E4, F4, F5] by decide,
      show ![A0, B0, E0, C1, E1, D2, D3, E3, E4, F4, F5] ∘ (2 : Fin 11).succAbove = ![A0, B0, C1, E1, D2, D3, E3, E4, F4, F5] by decide,
      show ![A0, B0, E0, C1, E1, D2, D3, E3, E4, F4, F5] ∘ (3 : Fin 11).succAbove = ![A0, B0, E0, E1, D2, D3, E3, E4, F4, F5] by decide,
      show ![A0, B0, E0, C1, E1, D2, D3, E3, E4, F4, F5] ∘ (4 : Fin 11).succAbove = ![A0, B0, E0, C1, D2, D3, E3, E4, F4, F5] by decide,
      show ![A0, B0, E0, C1, E1, D2, D3, E3, E4, F4, F5] ∘ (5 : Fin 11).succAbove = ![A0, B0, E0, C1, E1, D3, E3, E4, F4, F5] by decide,
      show ![A0, B0, E0, C1, E1, D2, D3, E3, E4, F4, F5] ∘ (6 : Fin 11).succAbove = ![A0, B0, E0, C1, E1, D2, E3, E4, F4, F5] by decide,
      show ![A0, B0, E0, C1, E1, D2, D3, E3, E4, F4, F5] ∘ (7 : Fin 11).succAbove = ![A0, B0, E0, C1, E1, D2, D3, E4, F4, F5] by decide,
      show ![A0, B0, E0, C1, E1, D2, D3, E3, E4, F4, F5] ∘ (8 : Fin 11).succAbove = ![A0, B0, E0, C1, E1, D2, D3, E3, F4, F5] by decide,
      show ![A0, B0, E0, C1, E1, D2, D3, E3, E4, F4, F5] ∘ (9 : Fin 11).succAbove = ![A0, B0, E0, C1, E1, D2, D3, E3, E4, F5] by decide,
      show ![A0, B0, E0, C1, E1, D2, D3, E3, E4, F4, F5] ∘ (10 : Fin 11).succAbove = ![A0, B0, E0, C1, E1, D2, D3, E3, E4, F4] by decide] at E
  rw [apices5 h, zero9 h, rename14 h, rename13 h, rename12 h, zero10 h, rename11 h] at E
  linarith only [root5 h,E]

private theorem root6 : D ≤ -G ![B4, C4, E0, F1, D2, D4, E3, E4, F4, F5] := by
  have E := h.lower (Cell.row (4 : Fin 6) (Cell.row (4 : Fin 6) (Cell.col (1 : Fin 3) (Cell.col (2 : Fin 3) (Cell.col (0 : Fin 3) (Cell.row (1 : Fin 3) (Cell.col (0 : Fin 2) (Cell.row (0 : Fin 2) (Cell.col (0 : Fin 1) Cell.start)))))))))
  rw [show reindexRows Fin.succ (newRow (4 : Fin 6) (newRow (4 : Fin 6) (fresh (1 : Fin 3) (fresh (2 : Fin 3) (fresh (0 : Fin 3) (newRow (1 : Fin 3) (fresh (0 : Fin 2) (newRow (0 : Fin 2) (fresh (0 : Fin 1) (fun _ => (0,0) : Path 1 1 1)))))))))) = ![B4, C4, E0, F1, D2, D4, E3, E4, F4, F5] by decide] at E
  norm_num at E
  exact E

private theorem apices6 : G ![A4, C4, E0, F1, D2, D4, E3, E4, F4, F5] = -G ![B4, C4, E0, F1, D2, D4, E3, E4, F4, F5] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

set_option maxHeartbeats 600000 in
theorem relation6 : 2*D ≤ G ![A4, B4, E0, F1, D2, D4, E3, E4, F4, F5] + G ![A4, B4, C4, E0, F1, D2, E3, E4, F4, F5] + 2 * G ![A4, B4, C4, E0, F1, D2, D4, E3, F4, F5] := by
  have E := h.closed ![A4, B4, C4, E0, F1, D2, D4, E3, E4, F4, F5]
  rw [expand11 (fun i => G (![A4, B4, C4, E0, F1, D2, D4, E3, E4, F4, F5] ∘ i.succAbove))] at E
  rw [show ![A4, B4, C4, E0, F1, D2, D4, E3, E4, F4, F5] ∘ (0 : Fin 11).succAbove = ![B4, C4, E0, F1, D2, D4, E3, E4, F4, F5] by decide,
      show ![A4, B4, C4, E0, F1, D2, D4, E3, E4, F4, F5] ∘ (1 : Fin 11).succAbove = ![A4, C4, E0, F1, D2, D4, E3, E4, F4, F5] by decide,
      show ![A4, B4, C4, E0, F1, D2, D4, E3, E4, F4, F5] ∘ (2 : Fin 11).succAbove = ![A4, B4, E0, F1, D2, D4, E3, E4, F4, F5] by decide,
      show ![A4, B4, C4, E0, F1, D2, D4, E3, E4, F4, F5] ∘ (3 : Fin 11).succAbove = ![A4, B4, C4, F1, D2, D4, E3, E4, F4, F5] by decide,
      show ![A4, B4, C4, E0, F1, D2, D4, E3, E4, F4, F5] ∘ (4 : Fin 11).succAbove = ![A4, B4, C4, E0, D2, D4, E3, E4, F4, F5] by decide,
      show ![A4, B4, C4, E0, F1, D2, D4, E3, E4, F4, F5] ∘ (5 : Fin 11).succAbove = ![A4, B4, C4, E0, F1, D4, E3, E4, F4, F5] by decide,
      show ![A4, B4, C4, E0, F1, D2, D4, E3, E4, F4, F5] ∘ (6 : Fin 11).succAbove = ![A4, B4, C4, E0, F1, D2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C4, E0, F1, D2, D4, E3, E4, F4, F5] ∘ (7 : Fin 11).succAbove = ![A4, B4, C4, E0, F1, D2, D4, E4, F4, F5] by decide,
      show ![A4, B4, C4, E0, F1, D2, D4, E3, E4, F4, F5] ∘ (8 : Fin 11).succAbove = ![A4, B4, C4, E0, F1, D2, D4, E3, F4, F5] by decide,
      show ![A4, B4, C4, E0, F1, D2, D4, E3, E4, F4, F5] ∘ (9 : Fin 11).succAbove = ![A4, B4, C4, E0, F1, D2, D4, E3, E4, F5] by decide,
      show ![A4, B4, C4, E0, F1, D2, D4, E3, E4, F4, F5] ∘ (10 : Fin 11).succAbove = ![A4, B4, C4, E0, F1, D2, D4, E3, E4, F4] by decide] at E
  rw [apices6 h, zero41 h, rename15 h, zero42 h, zero43 h, zero40 h, zero44 h] at E
  linarith only [root6 h,E]

private theorem root7 : D ≤ -G ![B4, C0, D0, D4, E1, F2, E3, E4, F4, F5] := by
  have E := h.lower (Cell.row (4 : Fin 6) (Cell.row (0 : Fin 6) (Cell.col (0 : Fin 3) (Cell.row (3 : Fin 5) (Cell.col (0 : Fin 2) (Cell.col (1 : Fin 2) (Cell.col (0 : Fin 2) (Cell.row (0 : Fin 2) (Cell.col (0 : Fin 1) Cell.start)))))))))
  rw [show reindexRows Fin.succ (newRow (4 : Fin 6) (newRow (0 : Fin 6) (fresh (0 : Fin 3) (newRow (3 : Fin 5) (fresh (0 : Fin 2) (fresh (1 : Fin 2) (fresh (0 : Fin 2) (newRow (0 : Fin 2) (fresh (0 : Fin 1) (fun _ => (0,0) : Path 1 1 1)))))))))) = ![B4, C0, D0, D4, E1, F2, E3, E4, F4, F5] by decide] at E
  norm_num at E
  exact E

private theorem apices7 : G ![A4, C0, D0, D4, E1, F2, E3, E4, F4, F5] = -G ![B4, C0, D0, D4, E1, F2, E3, E4, F4, F5] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

set_option maxHeartbeats 600000 in
theorem relation7 : 2*D ≤ G ![A4, B4, E0, F1, D2, D4, E3, E4, F4, F5] - G ![A4, B4, C4, E0, F1, D2, E3, E4, F4, F5] + G ![A4, B4, C0, D0, E1, F2, E3, E4, F4, F5] + 2 * G ![A1, B1, C0, D0, D1, F1, E2, E3, F4, F5] := by
  have E := h.closed ![A4, B4, C0, D0, D4, E1, F2, E3, E4, F4, F5]
  rw [expand11 (fun i => G (![A4, B4, C0, D0, D4, E1, F2, E3, E4, F4, F5] ∘ i.succAbove))] at E
  rw [show ![A4, B4, C0, D0, D4, E1, F2, E3, E4, F4, F5] ∘ (0 : Fin 11).succAbove = ![B4, C0, D0, D4, E1, F2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C0, D0, D4, E1, F2, E3, E4, F4, F5] ∘ (1 : Fin 11).succAbove = ![A4, C0, D0, D4, E1, F2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C0, D0, D4, E1, F2, E3, E4, F4, F5] ∘ (2 : Fin 11).succAbove = ![A4, B4, D0, D4, E1, F2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C0, D0, D4, E1, F2, E3, E4, F4, F5] ∘ (3 : Fin 11).succAbove = ![A4, B4, C0, D4, E1, F2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C0, D0, D4, E1, F2, E3, E4, F4, F5] ∘ (4 : Fin 11).succAbove = ![A4, B4, C0, D0, E1, F2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C0, D0, D4, E1, F2, E3, E4, F4, F5] ∘ (5 : Fin 11).succAbove = ![A4, B4, C0, D0, D4, F2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C0, D0, D4, E1, F2, E3, E4, F4, F5] ∘ (6 : Fin 11).succAbove = ![A4, B4, C0, D0, D4, E1, E3, E4, F4, F5] by decide,
      show ![A4, B4, C0, D0, D4, E1, F2, E3, E4, F4, F5] ∘ (7 : Fin 11).succAbove = ![A4, B4, C0, D0, D4, E1, F2, E4, F4, F5] by decide,
      show ![A4, B4, C0, D0, D4, E1, F2, E3, E4, F4, F5] ∘ (8 : Fin 11).succAbove = ![A4, B4, C0, D0, D4, E1, F2, E3, F4, F5] by decide,
      show ![A4, B4, C0, D0, D4, E1, F2, E3, E4, F4, F5] ∘ (9 : Fin 11).succAbove = ![A4, B4, C0, D0, D4, E1, F2, E3, E4, F5] by decide,
      show ![A4, B4, C0, D0, D4, E1, F2, E3, E4, F4, F5] ∘ (10 : Fin 11).succAbove = ![A4, B4, C0, D0, D4, E1, F2, E3, E4, F4] by decide] at E
  rw [apices7 h, zero33 h, rename19 h, rename18 h, zero34 h, zero32 h, zero35 h, rename17 h, rename16 h] at E
  linarith only [root7 h,E]

private theorem root8 : D ≤ -G ![B4, C4, D0, D1, F1, E2, E3, E4, F4, F5] := by
  have E := h.lower (Cell.row (4 : Fin 6) (Cell.row (4 : Fin 6) (Cell.col (0 : Fin 3) (Cell.row (0 : Fin 5) (Cell.col (1 : Fin 2) (Cell.col (0 : Fin 2) (Cell.col (0 : Fin 2) (Cell.row (0 : Fin 2) (Cell.col (0 : Fin 1) Cell.start)))))))))
  rw [show reindexRows Fin.succ (newRow (4 : Fin 6) (newRow (4 : Fin 6) (fresh (0 : Fin 3) (newRow (0 : Fin 5) (fresh (1 : Fin 2) (fresh (0 : Fin 2) (fresh (0 : Fin 2) (newRow (0 : Fin 2) (fresh (0 : Fin 1) (fun _ => (0,0) : Path 1 1 1)))))))))) = ![B4, C4, D0, D1, F1, E2, E3, E4, F4, F5] by decide] at E
  norm_num at E
  exact E

private theorem apices8 : G ![A4, C4, D0, D1, F1, E2, E3, E4, F4, F5] = -G ![B4, C4, D0, D1, F1, E2, E3, E4, F4, F5] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

set_option maxHeartbeats 600000 in
theorem relation8 : 2*D ≤ G ![A4, B4, D0, D1, F1, E2, E3, E4, F4, F5] + G ![A4, B4, C4, E0, F1, D2, E3, E4, F4, F5] - G ![A4, B4, C4, E0, F1, D2, D4, E3, F4, F5] + G ![A0, B0, C0, F0, D1, D2, E3, E4, F4, F5] - G ![A4, B4, C4, D0, D1, F1, E2, E3, E4, F5] := by
  have E := h.closed ![A4, B4, C4, D0, D1, F1, E2, E3, E4, F4, F5]
  rw [expand11 (fun i => G (![A4, B4, C4, D0, D1, F1, E2, E3, E4, F4, F5] ∘ i.succAbove))] at E
  rw [show ![A4, B4, C4, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (0 : Fin 11).succAbove = ![B4, C4, D0, D1, F1, E2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C4, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (1 : Fin 11).succAbove = ![A4, C4, D0, D1, F1, E2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C4, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (2 : Fin 11).succAbove = ![A4, B4, D0, D1, F1, E2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C4, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (3 : Fin 11).succAbove = ![A4, B4, C4, D1, F1, E2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C4, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (4 : Fin 11).succAbove = ![A4, B4, C4, D0, F1, E2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C4, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (5 : Fin 11).succAbove = ![A4, B4, C4, D0, D1, E2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C4, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (6 : Fin 11).succAbove = ![A4, B4, C4, D0, D1, F1, E3, E4, F4, F5] by decide,
      show ![A4, B4, C4, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (7 : Fin 11).succAbove = ![A4, B4, C4, D0, D1, F1, E2, E4, F4, F5] by decide,
      show ![A4, B4, C4, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (8 : Fin 11).succAbove = ![A4, B4, C4, D0, D1, F1, E2, E3, F4, F5] by decide,
      show ![A4, B4, C4, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (9 : Fin 11).succAbove = ![A4, B4, C4, D0, D1, F1, E2, E3, E4, F5] by decide,
      show ![A4, B4, C4, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (10 : Fin 11).succAbove = ![A4, B4, C4, D0, D1, F1, E2, E3, E4, F4] by decide] at E
  rw [apices8 h, zero36 h, rename22 h, zero37 h, zero38 h, rename21 h, rename20 h, zero39 h] at E
  linarith only [root8 h,E]

private theorem root9 : D ≤ -G ![B4, C0, D0, D1, F1, E2, E3, E4, F4, F5] := by
  have E := h.lower (Cell.row (4 : Fin 6) (Cell.row (0 : Fin 6) (Cell.col (0 : Fin 3) (Cell.row (0 : Fin 5) (Cell.col (1 : Fin 2) (Cell.col (0 : Fin 2) (Cell.col (0 : Fin 2) (Cell.row (0 : Fin 2) (Cell.col (0 : Fin 1) Cell.start)))))))))
  rw [show reindexRows Fin.succ (newRow (4 : Fin 6) (newRow (0 : Fin 6) (fresh (0 : Fin 3) (newRow (0 : Fin 5) (fresh (1 : Fin 2) (fresh (0 : Fin 2) (fresh (0 : Fin 2) (newRow (0 : Fin 2) (fresh (0 : Fin 1) (fun _ => (0,0) : Path 1 1 1)))))))))) = ![B4, C0, D0, D1, F1, E2, E3, E4, F4, F5] by decide] at E
  norm_num at E
  exact E

private theorem apices9 : G ![A4, C0, D0, D1, F1, E2, E3, E4, F4, F5] = -G ![B4, C0, D0, D1, F1, E2, E3, E4, F4, F5] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

set_option maxHeartbeats 600000 in
theorem relation9 : 2*D ≤ G ![A4, B4, D0, D1, F1, E2, E3, E4, F4, F5] - G ![A4, B4, C0, D1, F1, E2, E3, E4, F4, F5] + G ![A4, B4, C0, D0, E1, F2, E3, E4, F4, F5] - G ![A4, B4, C0, D0, D1, E2, E3, E4, F4, F5] + G ![A0, B0, F0, C1, D1, D2, F2, E3, E4, F5] - G ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F5] := by
  have E := h.closed ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F4, F5]
  rw [expand11 (fun i => G (![A4, B4, C0, D0, D1, F1, E2, E3, E4, F4, F5] ∘ i.succAbove))] at E
  rw [show ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (0 : Fin 11).succAbove = ![B4, C0, D0, D1, F1, E2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (1 : Fin 11).succAbove = ![A4, C0, D0, D1, F1, E2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (2 : Fin 11).succAbove = ![A4, B4, D0, D1, F1, E2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (3 : Fin 11).succAbove = ![A4, B4, C0, D1, F1, E2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (4 : Fin 11).succAbove = ![A4, B4, C0, D0, F1, E2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (5 : Fin 11).succAbove = ![A4, B4, C0, D0, D1, E2, E3, E4, F4, F5] by decide,
      show ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (6 : Fin 11).succAbove = ![A4, B4, C0, D0, D1, F1, E3, E4, F4, F5] by decide,
      show ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (7 : Fin 11).succAbove = ![A4, B4, C0, D0, D1, F1, E2, E4, F4, F5] by decide,
      show ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (8 : Fin 11).succAbove = ![A4, B4, C0, D0, D1, F1, E2, E3, F4, F5] by decide,
      show ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (9 : Fin 11).succAbove = ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F5] by decide,
      show ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F4, F5] ∘ (10 : Fin 11).succAbove = ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F4] by decide] at E
  rw [apices9 h, zero29 h, rename24 h, zero30 h, zero31 h, rename23 h] at E
  linarith only [root9 h,E]

private theorem root10 : D ≤ -G ![B3, C0, E0, D1, D2, E2, E3, F3, F4, F5] := by
  have E := h.lower (Cell.row (3 : Fin 6) (Cell.row (0 : Fin 6) (Cell.col (1 : Fin 3) (Cell.col (0 : Fin 3) (Cell.row (0 : Fin 4) (Cell.col (0 : Fin 2) (Cell.row (0 : Fin 3) (Cell.col (0 : Fin 1) (Cell.col (0 : Fin 1) Cell.start)))))))))
  rw [show reindexRows Fin.succ (newRow (3 : Fin 6) (newRow (0 : Fin 6) (fresh (1 : Fin 3) (fresh (0 : Fin 3) (newRow (0 : Fin 4) (fresh (0 : Fin 2) (newRow (0 : Fin 3) (fresh (0 : Fin 1) (fresh (0 : Fin 1) (fun _ => (0,0) : Path 1 1 1)))))))))) = ![B3, C0, E0, D1, D2, E2, E3, F3, F4, F5] by decide] at E
  norm_num at E
  exact E

private theorem apices10 : G ![A3, C0, E0, D1, D2, E2, E3, F3, F4, F5] = -G ![B3, C0, E0, D1, D2, E2, E3, F3, F4, F5] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

set_option maxHeartbeats 600000 in
theorem relation10 : 2*D ≤ G ![A4, B4, D0, D1, F1, E2, E3, E4, F4, F5] - G ![A3, B3, C0, D1, D2, E2, E3, F3, F4, F5] + G ![A4, B4, C0, D1, F1, E2, E3, E4, F4, F5] - G ![A1, B1, C0, D0, D1, F1, E2, E3, F4, F5] - G ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F5] - G ![A0, B0, E0, C1, E1, D2, D3, E4, F4, F5] := by
  have E := h.closed ![A3, B3, C0, E0, D1, D2, E2, E3, F3, F4, F5]
  rw [expand11 (fun i => G (![A3, B3, C0, E0, D1, D2, E2, E3, F3, F4, F5] ∘ i.succAbove))] at E
  rw [show ![A3, B3, C0, E0, D1, D2, E2, E3, F3, F4, F5] ∘ (0 : Fin 11).succAbove = ![B3, C0, E0, D1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A3, B3, C0, E0, D1, D2, E2, E3, F3, F4, F5] ∘ (1 : Fin 11).succAbove = ![A3, C0, E0, D1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A3, B3, C0, E0, D1, D2, E2, E3, F3, F4, F5] ∘ (2 : Fin 11).succAbove = ![A3, B3, E0, D1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A3, B3, C0, E0, D1, D2, E2, E3, F3, F4, F5] ∘ (3 : Fin 11).succAbove = ![A3, B3, C0, D1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A3, B3, C0, E0, D1, D2, E2, E3, F3, F4, F5] ∘ (4 : Fin 11).succAbove = ![A3, B3, C0, E0, D2, E2, E3, F3, F4, F5] by decide,
      show ![A3, B3, C0, E0, D1, D2, E2, E3, F3, F4, F5] ∘ (5 : Fin 11).succAbove = ![A3, B3, C0, E0, D1, E2, E3, F3, F4, F5] by decide,
      show ![A3, B3, C0, E0, D1, D2, E2, E3, F3, F4, F5] ∘ (6 : Fin 11).succAbove = ![A3, B3, C0, E0, D1, D2, E3, F3, F4, F5] by decide,
      show ![A3, B3, C0, E0, D1, D2, E2, E3, F3, F4, F5] ∘ (7 : Fin 11).succAbove = ![A3, B3, C0, E0, D1, D2, E2, F3, F4, F5] by decide,
      show ![A3, B3, C0, E0, D1, D2, E2, E3, F3, F4, F5] ∘ (8 : Fin 11).succAbove = ![A3, B3, C0, E0, D1, D2, E2, E3, F4, F5] by decide,
      show ![A3, B3, C0, E0, D1, D2, E2, E3, F3, F4, F5] ∘ (9 : Fin 11).succAbove = ![A3, B3, C0, E0, D1, D2, E2, E3, F3, F5] by decide,
      show ![A3, B3, C0, E0, D1, D2, E2, E3, F3, F4, F5] ∘ (10 : Fin 11).succAbove = ![A3, B3, C0, E0, D1, D2, E2, E3, F3, F4] by decide] at E
  rw [apices10 h, zero25 h, zero26 h, rename29 h, rename28 h, rename27 h, rename26 h, zero27 h, rename25 h] at E
  linarith only [root10 h,E]

private theorem root11 : D ≤ G ![B0, F0, C1, D1, D2, D3, E3, E4, F4, F5] := by
  have E := h.lower (Cell.row (0 : Fin 6) (Cell.col (3 : Fin 4) (Cell.row (0 : Fin 5) (Cell.col (0 : Fin 3) (Cell.col (0 : Fin 3) (Cell.row (0 : Fin 3) (Cell.col (0 : Fin 2) (Cell.row (0 : Fin 2) (Cell.col (0 : Fin 1) Cell.start)))))))))
  rw [show reindexRows Fin.succ (newRow (0 : Fin 6) (fresh (3 : Fin 4) (newRow (0 : Fin 5) (fresh (0 : Fin 3) (fresh (0 : Fin 3) (newRow (0 : Fin 3) (fresh (0 : Fin 2) (newRow (0 : Fin 2) (fresh (0 : Fin 1) (fun _ => (0,0) : Path 1 1 1)))))))))) = ![B0, F0, C1, D1, D2, D3, E3, E4, F4, F5] by decide] at E
  norm_num at E
  exact E

private theorem apices11 : G ![A0, F0, C1, D1, D2, D3, E3, E4, F4, F5] = -G ![B0, F0, C1, D1, D2, D3, E3, E4, F4, F5] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

set_option maxHeartbeats 600000 in
theorem relation11 : 2*D ≤ - G ![A0, B0, C1, D1, D2, D3, E3, E4, F4, F5] + G ![A0, B0, F0, D1, D2, D3, E3, E4, F4, F5] - G ![A0, B0, F0, C1, D2, D3, E3, E4, F4, F5] - G ![A0, B0, F0, C1, D1, D2, E3, E4, F4, F5] + G ![A0, B0, F0, C1, D1, D2, D3, E4, F4, F5] + G ![A0, B0, F0, C1, E1, D2, E2, E3, F4, F5] + G ![A0, B0, F0, C1, D1, D2, D3, E3, E4, F5] := by
  have E := h.closed ![A0, B0, F0, C1, D1, D2, D3, E3, E4, F4, F5]
  rw [expand11 (fun i => G (![A0, B0, F0, C1, D1, D2, D3, E3, E4, F4, F5] ∘ i.succAbove))] at E
  rw [show ![A0, B0, F0, C1, D1, D2, D3, E3, E4, F4, F5] ∘ (0 : Fin 11).succAbove = ![B0, F0, C1, D1, D2, D3, E3, E4, F4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, D3, E3, E4, F4, F5] ∘ (1 : Fin 11).succAbove = ![A0, F0, C1, D1, D2, D3, E3, E4, F4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, D3, E3, E4, F4, F5] ∘ (2 : Fin 11).succAbove = ![A0, B0, C1, D1, D2, D3, E3, E4, F4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, D3, E3, E4, F4, F5] ∘ (3 : Fin 11).succAbove = ![A0, B0, F0, D1, D2, D3, E3, E4, F4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, D3, E3, E4, F4, F5] ∘ (4 : Fin 11).succAbove = ![A0, B0, F0, C1, D2, D3, E3, E4, F4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, D3, E3, E4, F4, F5] ∘ (5 : Fin 11).succAbove = ![A0, B0, F0, C1, D1, D3, E3, E4, F4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, D3, E3, E4, F4, F5] ∘ (6 : Fin 11).succAbove = ![A0, B0, F0, C1, D1, D2, E3, E4, F4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, D3, E3, E4, F4, F5] ∘ (7 : Fin 11).succAbove = ![A0, B0, F0, C1, D1, D2, D3, E4, F4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, D3, E3, E4, F4, F5] ∘ (8 : Fin 11).succAbove = ![A0, B0, F0, C1, D1, D2, D3, E3, F4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, D3, E3, E4, F4, F5] ∘ (9 : Fin 11).succAbove = ![A0, B0, F0, C1, D1, D2, D3, E3, E4, F5] by decide,
      show ![A0, B0, F0, C1, D1, D2, D3, E3, E4, F4, F5] ∘ (10 : Fin 11).succAbove = ![A0, B0, F0, C1, D1, D2, D3, E3, E4, F4] by decide] at E
  rw [apices11 h, zero11 h, rename30 h, zero14 h] at E
  linarith only [root11 h,E]

private theorem root12 : D ≤ G ![B0, D0, C1, D1, D2, E2, E3, F3, F4, F5] := by
  have E := h.lower (Cell.row (0 : Fin 6) (Cell.col (1 : Fin 4) (Cell.row (0 : Fin 5) (Cell.col (0 : Fin 3) (Cell.row (0 : Fin 4) (Cell.col (0 : Fin 2) (Cell.row (0 : Fin 3) (Cell.col (0 : Fin 1) (Cell.col (0 : Fin 1) Cell.start)))))))))
  rw [show reindexRows Fin.succ (newRow (0 : Fin 6) (fresh (1 : Fin 4) (newRow (0 : Fin 5) (fresh (0 : Fin 3) (newRow (0 : Fin 4) (fresh (0 : Fin 2) (newRow (0 : Fin 3) (fresh (0 : Fin 1) (fresh (0 : Fin 1) (fun _ => (0,0) : Path 1 1 1)))))))))) = ![B0, D0, C1, D1, D2, E2, E3, F3, F4, F5] by decide] at E
  norm_num at E
  exact E

private theorem apices12 : G ![A0, D0, C1, D1, D2, E2, E3, F3, F4, F5] = -G ![B0, D0, C1, D1, D2, E2, E3, F3, F4, F5] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

set_option maxHeartbeats 600000 in
theorem relation12 : 2*D ≤ - G ![A0, B0, C1, D1, D2, E2, E3, F3, F4, F5] + G ![A0, B0, F0, D1, D2, D3, E3, E4, F4, F5] - G ![A0, B0, D0, C1, D2, E2, E3, F3, F4, F5] - G ![A1, B1, C0, D0, D1, E2, E3, F3, F4, F5] - G ![A0, B0, F0, C1, D1, D2, D3, E4, F4, F5] + G ![A2, B2, C0, E0, D1, E1, E2, F3, F4, F5] - G ![A0, B0, E0, C1, E1, D2, D3, E4, F4, F5] := by
  have E := h.closed ![A0, B0, D0, C1, D1, D2, E2, E3, F3, F4, F5]
  rw [expand11 (fun i => G (![A0, B0, D0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ i.succAbove))] at E
  rw [show ![A0, B0, D0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (0 : Fin 11).succAbove = ![B0, D0, C1, D1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A0, B0, D0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (1 : Fin 11).succAbove = ![A0, D0, C1, D1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A0, B0, D0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (2 : Fin 11).succAbove = ![A0, B0, C1, D1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A0, B0, D0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (3 : Fin 11).succAbove = ![A0, B0, D0, D1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A0, B0, D0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (4 : Fin 11).succAbove = ![A0, B0, D0, C1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A0, B0, D0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (5 : Fin 11).succAbove = ![A0, B0, D0, C1, D1, E2, E3, F3, F4, F5] by decide,
      show ![A0, B0, D0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (6 : Fin 11).succAbove = ![A0, B0, D0, C1, D1, D2, E3, F3, F4, F5] by decide,
      show ![A0, B0, D0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (7 : Fin 11).succAbove = ![A0, B0, D0, C1, D1, D2, E2, F3, F4, F5] by decide,
      show ![A0, B0, D0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (8 : Fin 11).succAbove = ![A0, B0, D0, C1, D1, D2, E2, E3, F4, F5] by decide,
      show ![A0, B0, D0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (9 : Fin 11).succAbove = ![A0, B0, D0, C1, D1, D2, E2, E3, F3, F5] by decide,
      show ![A0, B0, D0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (10 : Fin 11).succAbove = ![A0, B0, D0, C1, D1, D2, E2, E3, F3, F4] by decide] at E
  rw [apices12 h, zero6 h, zero7 h, rename35 h, rename34 h, rename33 h, rename32 h, rename31 h] at E
  linarith only [root12 h,E]

private theorem root13 : D ≤ G ![B3, C0, C1, D1, D2, E2, E3, F3, F4, F5] := by
  have E := h.lower (Cell.row (3 : Fin 6) (Cell.col (0 : Fin 4) (Cell.row (0 : Fin 5) (Cell.col (0 : Fin 3) (Cell.row (0 : Fin 4) (Cell.col (0 : Fin 2) (Cell.row (0 : Fin 3) (Cell.col (0 : Fin 1) (Cell.col (0 : Fin 1) Cell.start)))))))))
  rw [show reindexRows Fin.succ (newRow (3 : Fin 6) (fresh (0 : Fin 4) (newRow (0 : Fin 5) (fresh (0 : Fin 3) (newRow (0 : Fin 4) (fresh (0 : Fin 2) (newRow (0 : Fin 3) (fresh (0 : Fin 1) (fresh (0 : Fin 1) (fun _ => (0,0) : Path 1 1 1)))))))))) = ![B3, C0, C1, D1, D2, E2, E3, F3, F4, F5] by decide] at E
  norm_num at E
  exact E

private theorem apices13 : G ![A3, C0, C1, D1, D2, E2, E3, F3, F4, F5] = -G ![B3, C0, C1, D1, D2, E2, E3, F3, F4, F5] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

set_option maxHeartbeats 600000 in
theorem relation13 : 2*D ≤ G ![A3, B3, C0, D1, D2, E2, E3, F3, F4, F5] - G ![A1, B1, C0, D0, D1, F1, E2, E3, F4, F5] + G ![A4, B4, C0, D0, D1, E2, E3, E4, F4, F5] + G ![A4, B4, C4, D0, D1, F1, E2, E3, E4, F5] - G ![A4, B4, C0, D0, D1, F1, E2, E3, E4, F5] - G ![A3, B3, C0, C1, D1, D2, E2, E3, F4, F5] := by
  have E := h.closed ![A3, B3, C0, C1, D1, D2, E2, E3, F3, F4, F5]
  rw [expand11 (fun i => G (![A3, B3, C0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ i.succAbove))] at E
  rw [show ![A3, B3, C0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (0 : Fin 11).succAbove = ![B3, C0, C1, D1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A3, B3, C0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (1 : Fin 11).succAbove = ![A3, C0, C1, D1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A3, B3, C0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (2 : Fin 11).succAbove = ![A3, B3, C1, D1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A3, B3, C0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (3 : Fin 11).succAbove = ![A3, B3, C0, D1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A3, B3, C0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (4 : Fin 11).succAbove = ![A3, B3, C0, C1, D2, E2, E3, F3, F4, F5] by decide,
      show ![A3, B3, C0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (5 : Fin 11).succAbove = ![A3, B3, C0, C1, D1, E2, E3, F3, F4, F5] by decide,
      show ![A3, B3, C0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (6 : Fin 11).succAbove = ![A3, B3, C0, C1, D1, D2, E3, F3, F4, F5] by decide,
      show ![A3, B3, C0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (7 : Fin 11).succAbove = ![A3, B3, C0, C1, D1, D2, E2, F3, F4, F5] by decide,
      show ![A3, B3, C0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (8 : Fin 11).succAbove = ![A3, B3, C0, C1, D1, D2, E2, E3, F4, F5] by decide,
      show ![A3, B3, C0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (9 : Fin 11).succAbove = ![A3, B3, C0, C1, D1, D2, E2, E3, F3, F5] by decide,
      show ![A3, B3, C0, C1, D1, D2, E2, E3, F3, F4, F5] ∘ (10 : Fin 11).succAbove = ![A3, B3, C0, C1, D1, D2, E2, E3, F3, F4] by decide] at E
  rw [apices13 h, zero23 h, zero24 h, rename39 h, rename38 h, rename37 h, rename36 h, zero28 h] at E
  linarith only [root13 h,E]

private theorem root14 : D ≤ -G ![B0, D0, C1, C2, D2, D3, E3, E4, F4, F5] := by
  have E := h.lower (Cell.row (0 : Fin 6) (Cell.col (1 : Fin 4) (Cell.col (0 : Fin 4) (Cell.row (0 : Fin 4) (Cell.col (0 : Fin 3) (Cell.row (0 : Fin 3) (Cell.col (0 : Fin 2) (Cell.row (0 : Fin 2) (Cell.col (0 : Fin 1) Cell.start)))))))))
  rw [show reindexRows Fin.succ (newRow (0 : Fin 6) (fresh (1 : Fin 4) (fresh (0 : Fin 4) (newRow (0 : Fin 4) (fresh (0 : Fin 3) (newRow (0 : Fin 3) (fresh (0 : Fin 2) (newRow (0 : Fin 2) (fresh (0 : Fin 1) (fun _ => (0,0) : Path 1 1 1)))))))))) = ![B0, D0, C1, C2, D2, D3, E3, E4, F4, F5] by decide] at E
  norm_num at E
  exact E

private theorem apices14 : G ![A0, D0, C1, C2, D2, D3, E3, E4, F4, F5] = -G ![B0, D0, C1, C2, D2, D3, E3, E4, F4, F5] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

set_option maxHeartbeats 600000 in
theorem relation14 : 2*D ≤ G ![A0, B0, C1, C2, D2, D3, E3, E4, F4, F5] + G ![A0, B0, F0, C1, D2, D3, E3, E4, F4, F5] + G ![A3, B3, C0, C1, D1, D2, E2, E3, F4, F5] + G ![A0, B0, D0, C1, C2, D2, E3, E4, F4, F5] - G ![A0, B0, F0, C1, D1, D2, E3, E4, F4, F5] + G ![A0, B0, E0, C1, E1, D2, D3, E4, F4, F5] + G ![A0, B0, E0, C1, D2, D3, E3, E4, F4, F5] := by
  have E := h.closed ![A0, B0, D0, C1, C2, D2, D3, E3, E4, F4, F5]
  rw [expand11 (fun i => G (![A0, B0, D0, C1, C2, D2, D3, E3, E4, F4, F5] ∘ i.succAbove))] at E
  rw [show ![A0, B0, D0, C1, C2, D2, D3, E3, E4, F4, F5] ∘ (0 : Fin 11).succAbove = ![B0, D0, C1, C2, D2, D3, E3, E4, F4, F5] by decide,
      show ![A0, B0, D0, C1, C2, D2, D3, E3, E4, F4, F5] ∘ (1 : Fin 11).succAbove = ![A0, D0, C1, C2, D2, D3, E3, E4, F4, F5] by decide,
      show ![A0, B0, D0, C1, C2, D2, D3, E3, E4, F4, F5] ∘ (2 : Fin 11).succAbove = ![A0, B0, C1, C2, D2, D3, E3, E4, F4, F5] by decide,
      show ![A0, B0, D0, C1, C2, D2, D3, E3, E4, F4, F5] ∘ (3 : Fin 11).succAbove = ![A0, B0, D0, C2, D2, D3, E3, E4, F4, F5] by decide,
      show ![A0, B0, D0, C1, C2, D2, D3, E3, E4, F4, F5] ∘ (4 : Fin 11).succAbove = ![A0, B0, D0, C1, D2, D3, E3, E4, F4, F5] by decide,
      show ![A0, B0, D0, C1, C2, D2, D3, E3, E4, F4, F5] ∘ (5 : Fin 11).succAbove = ![A0, B0, D0, C1, C2, D3, E3, E4, F4, F5] by decide,
      show ![A0, B0, D0, C1, C2, D2, D3, E3, E4, F4, F5] ∘ (6 : Fin 11).succAbove = ![A0, B0, D0, C1, C2, D2, E3, E4, F4, F5] by decide,
      show ![A0, B0, D0, C1, C2, D2, D3, E3, E4, F4, F5] ∘ (7 : Fin 11).succAbove = ![A0, B0, D0, C1, C2, D2, D3, E4, F4, F5] by decide,
      show ![A0, B0, D0, C1, C2, D2, D3, E3, E4, F4, F5] ∘ (8 : Fin 11).succAbove = ![A0, B0, D0, C1, C2, D2, D3, E3, F4, F5] by decide,
      show ![A0, B0, D0, C1, C2, D2, D3, E3, E4, F4, F5] ∘ (9 : Fin 11).succAbove = ![A0, B0, D0, C1, C2, D2, D3, E3, E4, F5] by decide,
      show ![A0, B0, D0, C1, C2, D2, D3, E3, E4, F4, F5] ∘ (10 : Fin 11).succAbove = ![A0, B0, D0, C1, C2, D2, D3, E3, E4, F4] by decide] at E
  rw [apices14 h, zero5 h, rename44 h, rename43 h, rename42 h, rename41 h, rename40 h, zero8 h] at E
  linarith only [root14 h,E]

private theorem root15 : D ≤ -G ![B0, C0, C1, D1, D2, F2, E3, E4, F4, F5] := by
  have E := h.lower (Cell.row (0 : Fin 6) (Cell.col (0 : Fin 4) (Cell.row (0 : Fin 5) (Cell.col (0 : Fin 3) (Cell.row (0 : Fin 4) (Cell.col (1 : Fin 2) (Cell.col (0 : Fin 2) (Cell.row (0 : Fin 2) (Cell.col (0 : Fin 1) Cell.start)))))))))
  rw [show reindexRows Fin.succ (newRow (0 : Fin 6) (fresh (0 : Fin 4) (newRow (0 : Fin 5) (fresh (0 : Fin 3) (newRow (0 : Fin 4) (fresh (1 : Fin 2) (fresh (0 : Fin 2) (newRow (0 : Fin 2) (fresh (0 : Fin 1) (fun _ => (0,0) : Path 1 1 1)))))))))) = ![B0, C0, C1, D1, D2, F2, E3, E4, F4, F5] by decide] at E
  norm_num at E
  exact E

private theorem apices15 : G ![A0, C0, C1, D1, D2, F2, E3, E4, F4, F5] = -G ![B0, C0, C1, D1, D2, F2, E3, E4, F4, F5] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

set_option maxHeartbeats 600000 in
theorem relation15 : 2*D ≤ G ![A0, B0, C1, D1, D2, F2, E3, E4, F4, F5] - G ![A0, B0, C0, D1, D2, F2, E3, E4, F4, F5] - G ![A0, B0, F0, C1, D1, D2, D3, E3, E4, F5] - G ![A1, B1, C0, D0, D1, E2, E3, F3, F4, F5] - G ![A0, B0, D0, C1, C2, D2, E3, E4, F4, F5] + G ![A0, B0, D0, C1, D2, E2, E3, F3, F4, F5] + G ![A3, B3, C0, C1, D1, D2, E2, E3, F4, F5] := by
  have E := h.closed ![A0, B0, C0, C1, D1, D2, F2, E3, E4, F4, F5]
  rw [expand11 (fun i => G (![A0, B0, C0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ i.succAbove))] at E
  rw [show ![A0, B0, C0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (0 : Fin 11).succAbove = ![B0, C0, C1, D1, D2, F2, E3, E4, F4, F5] by decide,
      show ![A0, B0, C0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (1 : Fin 11).succAbove = ![A0, C0, C1, D1, D2, F2, E3, E4, F4, F5] by decide,
      show ![A0, B0, C0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (2 : Fin 11).succAbove = ![A0, B0, C1, D1, D2, F2, E3, E4, F4, F5] by decide,
      show ![A0, B0, C0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (3 : Fin 11).succAbove = ![A0, B0, C0, D1, D2, F2, E3, E4, F4, F5] by decide,
      show ![A0, B0, C0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (4 : Fin 11).succAbove = ![A0, B0, C0, C1, D2, F2, E3, E4, F4, F5] by decide,
      show ![A0, B0, C0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (5 : Fin 11).succAbove = ![A0, B0, C0, C1, D1, F2, E3, E4, F4, F5] by decide,
      show ![A0, B0, C0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (6 : Fin 11).succAbove = ![A0, B0, C0, C1, D1, D2, E3, E4, F4, F5] by decide,
      show ![A0, B0, C0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (7 : Fin 11).succAbove = ![A0, B0, C0, C1, D1, D2, F2, E4, F4, F5] by decide,
      show ![A0, B0, C0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (8 : Fin 11).succAbove = ![A0, B0, C0, C1, D1, D2, F2, E3, F4, F5] by decide,
      show ![A0, B0, C0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (9 : Fin 11).succAbove = ![A0, B0, C0, C1, D1, D2, F2, E3, E4, F5] by decide,
      show ![A0, B0, C0, C1, D1, D2, F2, E3, E4, F4, F5] ∘ (10 : Fin 11).succAbove = ![A0, B0, C0, C1, D1, D2, F2, E3, E4, F4] by decide] at E
  rw [apices15 h, zero0 h, rename49 h, rename48 h, zero1 h, rename47 h, rename46 h, rename45 h] at E
  linarith only [root15 h,E]


end
end ProductVolume.Singular.Four

