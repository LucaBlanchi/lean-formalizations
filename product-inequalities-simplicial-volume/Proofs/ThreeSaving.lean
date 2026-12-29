module

public import Proofs.Upper

@[expose] public section
open Equiv Finset
namespace ProductVolume.Singular.Three
noncomputable section
open Chain

variable {F : Path 5 4 7 → ℝ} {T : ℝ} (h : Table F T)

abbrev A0 : Fin 5 × Fin 4 := (0, 0)
abbrev A1 : Fin 5 × Fin 4 := (0, 1)
abbrev A2 : Fin 5 × Fin 4 := (0, 2)
abbrev A3 : Fin 5 × Fin 4 := (0, 3)
abbrev B0 : Fin 5 × Fin 4 := (1, 0)
abbrev B1 : Fin 5 × Fin 4 := (1, 1)
abbrev B2 : Fin 5 × Fin 4 := (1, 2)
abbrev B3 : Fin 5 × Fin 4 := (1, 3)
abbrev C0 : Fin 5 × Fin 4 := (2, 0)
abbrev C1 : Fin 5 × Fin 4 := (2, 1)
abbrev C2 : Fin 5 × Fin 4 := (2, 2)
abbrev C3 : Fin 5 × Fin 4 := (2, 3)
abbrev D0 : Fin 5 × Fin 4 := (3, 0)
abbrev D1 : Fin 5 × Fin 4 := (3, 1)
abbrev D2 : Fin 5 × Fin 4 := (3, 2)
abbrev D3 : Fin 5 × Fin 4 := (3, 3)
abbrev E0 : Fin 5 × Fin 4 := (4, 0)
abbrev E1 : Fin 5 × Fin 4 := (4, 1)
abbrev E2 : Fin 5 × Fin 4 := (4, 2)
abbrev E3 : Fin 5 × Fin 4 := (4, 3)

theorem expand8 (f : Fin 8 → ℝ) :
    (∑ i : Fin 8, (-1:ℝ)^i.val * f i) =
    f 0 - f 1 + f 2 - f 3 + f 4 - f 5 + f 6 - f 7 := by
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ]
  norm_num; ring

private theorem rev {x y : ℝ} (e : x = -y) : y = -x := by rw [e,neg_neg]

include h

private theorem eq0 : F ![B0, C1, D1, D2, E0, E2, E3] = -F ![C0, B0, B1, D1, D2, D3, E3] := by
  rw [rev (h.perm 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) _ (by decide)),
    rev (h.perm 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ (by decide)),
    rev (h.col 0 3 (by decide) _),
    rev (h.col 1 0 (by decide) _),
    rev (h.col 2 1 (by decide) _),
    rev (h.alt 0 1 (by decide) _),
    rev (h.alt 1 2 (by decide) _),
    rev (h.alt 2 3 (by decide) _),
    rev (h.alt 3 5 (by decide) _),
    rev (h.alt 4 6 (by decide) _),
    rev (h.alt 5 6 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

private theorem eq1 : F ![A0, C1, D1, D2, E0, E2, E3] = -F ![B0, C1, D1, D2, E0, E2, E3] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

private theorem eq2 : F ![B0, C1, D1, D2, D3, E0, E2] = F ![C0, B0, B1, B2, D2, D3, E3] := by
  rw [rev (h.perm 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) _ (by decide)),
    rev (h.perm 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ (by decide)),
    rev (h.col 0 3 (by decide) _),
    rev (h.col 1 0 (by decide) _),
    rev (h.alt 0 1 (by decide) _),
    rev (h.alt 1 2 (by decide) _),
    rev (h.alt 2 4 (by decide) _),
    rev (h.alt 4 6 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

private theorem eq3 : F ![A0, C1, D1, D2, D3, E0, E2] = -F ![B0, C1, D1, D2, D3, E0, E2] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

private theorem eq4 : F ![B0, C1, D0, D1, D2, D3, E0] = F ![C0, B0, B1, B2, B3, D3, E3] := by
  rw [rev (h.perm 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) _ (by decide)),
    rev (h.col 0 3 (by decide) _),
    rev (h.col 1 0 (by decide) _),
    rev (h.col 2 1 (by decide) _),
    rev (h.alt 0 1 (by decide) _),
    rev (h.alt 1 3 (by decide) _),
    rev (h.alt 2 4 (by decide) _),
    rev (h.alt 3 5 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

private theorem eq5 : F ![A0, C1, D0, D1, D2, D3, E0] = -F ![B0, C1, D0, D1, D2, D3, E0] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

private theorem eq6 : F ![B0, C1, C2, D1, E0, E1, E3] = -F ![C0, C1, B1, D1, D2, D3, E3] := by
  rw [rev (h.perm 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) _ (by decide)),
    rev (h.perm 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ (by decide)),
    rev (h.col 0 3 (by decide) _),
    rev (h.col 2 0 (by decide) _),
    rev (h.alt 0 2 (by decide) _),
    rev (h.alt 2 3 (by decide) _),
    rev (h.alt 3 5 (by decide) _),
    rev (h.alt 4 6 (by decide) _),
    rev (h.alt 5 6 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

private theorem eq7 : F ![A0, C1, C2, D1, E0, E1, E3] = -F ![B0, C1, C2, D1, E0, E1, E3] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

private theorem eq8 : F ![B0, C1, C2, D1, D3, E0, E3] = F ![C0, C1, B1, B2, D2, D3, E3] := by
  rw [rev (h.perm 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) _ (by decide)),
    rev (h.perm 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ (by decide)),
    rev (h.col 0 3 (by decide) _),
    rev (h.col 2 0 (by decide) _),
    rev (h.alt 0 2 (by decide) _),
    rev (h.alt 2 3 (by decide) _),
    rev (h.alt 3 4 (by decide) _),
    rev (h.alt 4 6 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

private theorem eq9 : F ![A0, C1, C2, D1, D3, E0, E3] = -F ![B0, C1, C2, D1, D3, E0, E3] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

private theorem eq10 : F ![B0, C1, C2, D0, D1, D3, E0] = -F ![C0, C1, B1, B2, B3, D3, E3] := by
  rw [rev (h.perm 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) _ (by decide)),
    rev (h.col 0 3 (by decide) _),
    rev (h.col 2 0 (by decide) _),
    rev (h.alt 0 2 (by decide) _),
    rev (h.alt 2 4 (by decide) _),
    rev (h.alt 3 5 (by decide) _),
    rev (h.alt 4 5 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

private theorem eq11 : F ![A0, C1, C2, D0, D1, D3, E0] = -F ![B0, C1, C2, D0, D1, D3, E0] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

private theorem eq12 : F ![B0, C0, C1, C2, D0, D3, E0] = F ![C0, C1, C2, B2, D2, E2, E3] := by
  rw [rev (h.perm 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) _ (by decide)),
    rev (h.col 0 2 (by decide) _),
    rev (h.alt 0 3 (by decide) _),
    rev (h.alt 1 2 (by decide) _),
    rev (h.alt 4 6 (by decide) _),
    rev (h.alt 5 6 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

private theorem eq13 : F ![A0, C0, C1, C2, D0, D3, E0] = -F ![B0, C0, C1, C2, D0, D3, E0] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

private theorem eq14 : F ![B0, C0, C1, C2, D3, E0, E3] = F ![C0, C1, C2, B2, D2, D3, E3] := by
  rw [rev (h.perm 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) _ (by decide)),
    rev (h.col 0 2 (by decide) _),
    rev (h.alt 0 3 (by decide) _),
    rev (h.alt 1 2 (by decide) _),
    rev (h.alt 4 5 (by decide) _),
    rev (h.alt 5 6 (by decide) _),
    neg_neg,
    neg_neg,
    neg_neg]
  congr 1
  decide

private theorem eq15 : F ![A0, C0, C1, C2, D3, E0, E3] = -F ![B0, C0, C1, C2, D3, E0, E3] := by
  rw [←neg_eq_iff_eq_neg,←h.skew]
  congr 1
  decide

private theorem eq16 : F ![A0, B0, C1, D0, D2, D3, E0] = -F ![A0, B0, C2, D0, D1, D3, E0] := by
  rw [rev (h.col 1 2 (by decide) _)]
  apply congrArg Neg.neg
  congr 1
  decide

private theorem eq17 : F ![A0, B0, C1, D2, D3, E0, E2] = -F ![A0, B0, C2, D1, D3, E0, E3] := by
  rw [rev (h.col 1 2 (by decide) _),
    rev (h.col 1 3 (by decide) _),
    rev (h.alt 3 4 (by decide) _),
    neg_neg]
  apply congrArg Neg.neg
  congr 1
  decide

private theorem eq18 : F ![A0, B0, C1, D2, E0, E2, E3] = -F ![A0, B0, C2, D1, E0, E1, E3] := by
  rw [rev (h.col 1 2 (by decide) _)]
  apply congrArg Neg.neg
  congr 1
  decide

private theorem eq19 : F ![A0, B0, C1, D1, D2, E0, E3] = -F ![A0, B0, C1, D1, D3, E0, E2] := by
  rw [rev (h.col 2 3 (by decide) _)]
  apply congrArg Neg.neg
  congr 1
  decide

private theorem eq20 : F ![A0, B0, C0, C2, D3, E0, E3] = 0 := h.absent 1 _ (by decide)

private theorem eq21 : F ![A0, B0, C1, C2, D0, D1, E0] = 0 := h.absent 3 _ (by decide)

private theorem eq22 : F ![A0, B0, C1, D0, D1, D3, E0] = 0 := h.absent 2 _ (by decide)

private theorem eq23 : F ![A0, B0, C1, D1, D2, E0, E2] = 0 := h.absent 3 _ (by decide)

private theorem eq24 : F ![A0, B0, C0, C1, D0, D3, E0] = 0 := h.absent 2 _ (by decide)

private theorem eq25 : F ![A0, B0, C1, D0, D1, D2, E0] = 0 := h.absent 3 _ (by decide)

private theorem eq26 : F ![A0, B0, C1, D1, E0, E1, E3] = 0 := h.absent 2 _ (by decide)

private theorem eq27 : F ![A0, B0, C0, C2, D0, D3, E0] = 0 := h.absent 1 _ (by decide)

private theorem eq28 : F ![A0, B0, C1, D1, D3, E0, E3] = 0 := h.absent 2 _ (by decide)

private theorem eq29 : F ![A0, B0, C1, C2, D1, E0, E1] = 0 := h.absent 3 _ (by decide)

private theorem eq30 : F ![A0, B0, C0, C1, C2, D0, E0] = 0 := h.absent 3 _ (by decide)

private theorem eq31 : F ![A0, B0, C0, C1, D3, E0, E3] = 0 := h.absent 2 _ (by decide)

set_option maxHeartbeats 1500000 in
theorem basic : |F ![C0, B0, D0, E0, E1, E2, E3] - F ![C0, B0, D0, D1, E1, E2, E3] + F ![C0, B0, D0, D1, D2, E2, E3] - F ![C0, B0, D0, D1, D2, D3, E3] + F ![C0, B0, B1, D1, E1, E2, E3] - F ![C0, B0, B1, D1, D2, E2, E3] + F ![C0, B0, B1, D1, D2, D3, E3] + F ![C0, B0, B1, B2, D2, E2, E3] - F ![C0, B0, B1, B2, D2, D3, E3] + F ![C0, B0, B1, B2, B3, D3, E3] - F ![C0, C1, B1, D1, E1, E2, E3] + F ![C0, C1, B1, D1, D2, E2, E3] - F ![C0, C1, B1, D1, D2, D3, E3] - F ![C0, C1, B1, B2, D2, E2, E3] + F ![C0, C1, B1, B2, D2, D3, E3] - F ![C0, C1, B1, B2, B3, D3, E3] + F ![C0, C1, C2, B2, D2, E2, E3] - F ![C0, C1, C2, B2, D2, D3, E3] + F ![C0, C1, C2, B2, B3, D3, E3] - F ![C0, C1, C2, C3, B3, D3, E3]| ≤ 19*T := by
  have h0 := h.closed ![A0, B0, C0, C1, C2, D0, D3, E0]
  rw [expand8 (fun i => F (![A0, B0, C0, C1, C2, D0, D3, E0] ∘ i.succAbove))] at h0
  rw [show ![A0, B0, C0, C1, C2, D0, D3, E0] ∘ (0 : Fin 8).succAbove = ![B0, C0, C1, C2, D0, D3, E0] by decide,
      show ![A0, B0, C0, C1, C2, D0, D3, E0] ∘ (1 : Fin 8).succAbove = ![A0, C0, C1, C2, D0, D3, E0] by decide,
      show ![A0, B0, C0, C1, C2, D0, D3, E0] ∘ (2 : Fin 8).succAbove = ![A0, B0, C1, C2, D0, D3, E0] by decide,
      show ![A0, B0, C0, C1, C2, D0, D3, E0] ∘ (3 : Fin 8).succAbove = ![A0, B0, C0, C2, D0, D3, E0] by decide,
      show ![A0, B0, C0, C1, C2, D0, D3, E0] ∘ (4 : Fin 8).succAbove = ![A0, B0, C0, C1, D0, D3, E0] by decide,
      show ![A0, B0, C0, C1, C2, D0, D3, E0] ∘ (5 : Fin 8).succAbove = ![A0, B0, C0, C1, C2, D3, E0] by decide,
      show ![A0, B0, C0, C1, C2, D0, D3, E0] ∘ (6 : Fin 8).succAbove = ![A0, B0, C0, C1, C2, D0, E0] by decide,
      show ![A0, B0, C0, C1, C2, D0, D3, E0] ∘ (7 : Fin 8).succAbove = ![A0, B0, C0, C1, C2, D0, D3] by decide] at h0
  rw [eq30 h, eq24 h, eq27 h, eq13 h, eq12 h] at h0
  have h1 := h.closed ![A0, B0, C0, C1, C2, D3, E0, E3]
  rw [expand8 (fun i => F (![A0, B0, C0, C1, C2, D3, E0, E3] ∘ i.succAbove))] at h1
  rw [show ![A0, B0, C0, C1, C2, D3, E0, E3] ∘ (0 : Fin 8).succAbove = ![B0, C0, C1, C2, D3, E0, E3] by decide,
      show ![A0, B0, C0, C1, C2, D3, E0, E3] ∘ (1 : Fin 8).succAbove = ![A0, C0, C1, C2, D3, E0, E3] by decide,
      show ![A0, B0, C0, C1, C2, D3, E0, E3] ∘ (2 : Fin 8).succAbove = ![A0, B0, C1, C2, D3, E0, E3] by decide,
      show ![A0, B0, C0, C1, C2, D3, E0, E3] ∘ (3 : Fin 8).succAbove = ![A0, B0, C0, C2, D3, E0, E3] by decide,
      show ![A0, B0, C0, C1, C2, D3, E0, E3] ∘ (4 : Fin 8).succAbove = ![A0, B0, C0, C1, D3, E0, E3] by decide,
      show ![A0, B0, C0, C1, C2, D3, E0, E3] ∘ (5 : Fin 8).succAbove = ![A0, B0, C0, C1, C2, E0, E3] by decide,
      show ![A0, B0, C0, C1, C2, D3, E0, E3] ∘ (6 : Fin 8).succAbove = ![A0, B0, C0, C1, C2, D3, E3] by decide,
      show ![A0, B0, C0, C1, C2, D3, E0, E3] ∘ (7 : Fin 8).succAbove = ![A0, B0, C0, C1, C2, D3, E0] by decide] at h1
  rw [eq31 h, eq20 h, eq15 h, eq14 h] at h1
  have h2 := h.closed ![A0, B0, C1, C2, D0, D1, D3, E0]
  rw [expand8 (fun i => F (![A0, B0, C1, C2, D0, D1, D3, E0] ∘ i.succAbove))] at h2
  rw [show ![A0, B0, C1, C2, D0, D1, D3, E0] ∘ (0 : Fin 8).succAbove = ![B0, C1, C2, D0, D1, D3, E0] by decide,
      show ![A0, B0, C1, C2, D0, D1, D3, E0] ∘ (1 : Fin 8).succAbove = ![A0, C1, C2, D0, D1, D3, E0] by decide,
      show ![A0, B0, C1, C2, D0, D1, D3, E0] ∘ (2 : Fin 8).succAbove = ![A0, B0, C2, D0, D1, D3, E0] by decide,
      show ![A0, B0, C1, C2, D0, D1, D3, E0] ∘ (3 : Fin 8).succAbove = ![A0, B0, C1, D0, D1, D3, E0] by decide,
      show ![A0, B0, C1, C2, D0, D1, D3, E0] ∘ (4 : Fin 8).succAbove = ![A0, B0, C1, C2, D1, D3, E0] by decide,
      show ![A0, B0, C1, C2, D0, D1, D3, E0] ∘ (5 : Fin 8).succAbove = ![A0, B0, C1, C2, D0, D3, E0] by decide,
      show ![A0, B0, C1, C2, D0, D1, D3, E0] ∘ (6 : Fin 8).succAbove = ![A0, B0, C1, C2, D0, D1, E0] by decide,
      show ![A0, B0, C1, C2, D0, D1, D3, E0] ∘ (7 : Fin 8).succAbove = ![A0, B0, C1, C2, D0, D1, D3] by decide] at h2
  rw [eq21 h, eq22 h, eq11 h, eq10 h] at h2
  have h3 := h.closed ![A0, B0, C1, C2, D1, D3, E0, E3]
  rw [expand8 (fun i => F (![A0, B0, C1, C2, D1, D3, E0, E3] ∘ i.succAbove))] at h3
  rw [show ![A0, B0, C1, C2, D1, D3, E0, E3] ∘ (0 : Fin 8).succAbove = ![B0, C1, C2, D1, D3, E0, E3] by decide,
      show ![A0, B0, C1, C2, D1, D3, E0, E3] ∘ (1 : Fin 8).succAbove = ![A0, C1, C2, D1, D3, E0, E3] by decide,
      show ![A0, B0, C1, C2, D1, D3, E0, E3] ∘ (2 : Fin 8).succAbove = ![A0, B0, C2, D1, D3, E0, E3] by decide,
      show ![A0, B0, C1, C2, D1, D3, E0, E3] ∘ (3 : Fin 8).succAbove = ![A0, B0, C1, D1, D3, E0, E3] by decide,
      show ![A0, B0, C1, C2, D1, D3, E0, E3] ∘ (4 : Fin 8).succAbove = ![A0, B0, C1, C2, D3, E0, E3] by decide,
      show ![A0, B0, C1, C2, D1, D3, E0, E3] ∘ (5 : Fin 8).succAbove = ![A0, B0, C1, C2, D1, E0, E3] by decide,
      show ![A0, B0, C1, C2, D1, D3, E0, E3] ∘ (6 : Fin 8).succAbove = ![A0, B0, C1, C2, D1, D3, E3] by decide,
      show ![A0, B0, C1, C2, D1, D3, E0, E3] ∘ (7 : Fin 8).succAbove = ![A0, B0, C1, C2, D1, D3, E0] by decide] at h3
  rw [eq28 h, eq9 h, eq8 h] at h3
  have h4 := h.closed ![A0, B0, C1, C2, D1, E0, E1, E3]
  rw [expand8 (fun i => F (![A0, B0, C1, C2, D1, E0, E1, E3] ∘ i.succAbove))] at h4
  rw [show ![A0, B0, C1, C2, D1, E0, E1, E3] ∘ (0 : Fin 8).succAbove = ![B0, C1, C2, D1, E0, E1, E3] by decide,
      show ![A0, B0, C1, C2, D1, E0, E1, E3] ∘ (1 : Fin 8).succAbove = ![A0, C1, C2, D1, E0, E1, E3] by decide,
      show ![A0, B0, C1, C2, D1, E0, E1, E3] ∘ (2 : Fin 8).succAbove = ![A0, B0, C2, D1, E0, E1, E3] by decide,
      show ![A0, B0, C1, C2, D1, E0, E1, E3] ∘ (3 : Fin 8).succAbove = ![A0, B0, C1, D1, E0, E1, E3] by decide,
      show ![A0, B0, C1, C2, D1, E0, E1, E3] ∘ (4 : Fin 8).succAbove = ![A0, B0, C1, C2, E0, E1, E3] by decide,
      show ![A0, B0, C1, C2, D1, E0, E1, E3] ∘ (5 : Fin 8).succAbove = ![A0, B0, C1, C2, D1, E1, E3] by decide,
      show ![A0, B0, C1, C2, D1, E0, E1, E3] ∘ (6 : Fin 8).succAbove = ![A0, B0, C1, C2, D1, E0, E3] by decide,
      show ![A0, B0, C1, C2, D1, E0, E1, E3] ∘ (7 : Fin 8).succAbove = ![A0, B0, C1, C2, D1, E0, E1] by decide] at h4
  rw [eq29 h, eq26 h, eq7 h, eq6 h] at h4
  have h5 := h.closed ![A0, B0, C1, D0, D1, D2, D3, E0]
  rw [expand8 (fun i => F (![A0, B0, C1, D0, D1, D2, D3, E0] ∘ i.succAbove))] at h5
  rw [show ![A0, B0, C1, D0, D1, D2, D3, E0] ∘ (0 : Fin 8).succAbove = ![B0, C1, D0, D1, D2, D3, E0] by decide,
      show ![A0, B0, C1, D0, D1, D2, D3, E0] ∘ (1 : Fin 8).succAbove = ![A0, C1, D0, D1, D2, D3, E0] by decide,
      show ![A0, B0, C1, D0, D1, D2, D3, E0] ∘ (2 : Fin 8).succAbove = ![A0, B0, D0, D1, D2, D3, E0] by decide,
      show ![A0, B0, C1, D0, D1, D2, D3, E0] ∘ (3 : Fin 8).succAbove = ![A0, B0, C1, D1, D2, D3, E0] by decide,
      show ![A0, B0, C1, D0, D1, D2, D3, E0] ∘ (4 : Fin 8).succAbove = ![A0, B0, C1, D0, D2, D3, E0] by decide,
      show ![A0, B0, C1, D0, D1, D2, D3, E0] ∘ (5 : Fin 8).succAbove = ![A0, B0, C1, D0, D1, D3, E0] by decide,
      show ![A0, B0, C1, D0, D1, D2, D3, E0] ∘ (6 : Fin 8).succAbove = ![A0, B0, C1, D0, D1, D2, E0] by decide,
      show ![A0, B0, C1, D0, D1, D2, D3, E0] ∘ (7 : Fin 8).succAbove = ![A0, B0, C1, D0, D1, D2, D3] by decide] at h5
  rw [eq25 h, eq22 h, eq16 h, eq5 h, eq4 h] at h5
  have h6 := h.closed ![A0, B0, C1, D1, D2, D3, E0, E2]
  rw [expand8 (fun i => F (![A0, B0, C1, D1, D2, D3, E0, E2] ∘ i.succAbove))] at h6
  rw [show ![A0, B0, C1, D1, D2, D3, E0, E2] ∘ (0 : Fin 8).succAbove = ![B0, C1, D1, D2, D3, E0, E2] by decide,
      show ![A0, B0, C1, D1, D2, D3, E0, E2] ∘ (1 : Fin 8).succAbove = ![A0, C1, D1, D2, D3, E0, E2] by decide,
      show ![A0, B0, C1, D1, D2, D3, E0, E2] ∘ (2 : Fin 8).succAbove = ![A0, B0, D1, D2, D3, E0, E2] by decide,
      show ![A0, B0, C1, D1, D2, D3, E0, E2] ∘ (3 : Fin 8).succAbove = ![A0, B0, C1, D2, D3, E0, E2] by decide,
      show ![A0, B0, C1, D1, D2, D3, E0, E2] ∘ (4 : Fin 8).succAbove = ![A0, B0, C1, D1, D3, E0, E2] by decide,
      show ![A0, B0, C1, D1, D2, D3, E0, E2] ∘ (5 : Fin 8).succAbove = ![A0, B0, C1, D1, D2, E0, E2] by decide,
      show ![A0, B0, C1, D1, D2, D3, E0, E2] ∘ (6 : Fin 8).succAbove = ![A0, B0, C1, D1, D2, D3, E2] by decide,
      show ![A0, B0, C1, D1, D2, D3, E0, E2] ∘ (7 : Fin 8).succAbove = ![A0, B0, C1, D1, D2, D3, E0] by decide] at h6
  rw [eq23 h, eq17 h, eq3 h, eq2 h] at h6
  have h7 := h.closed ![A0, B0, C1, D1, D2, E0, E2, E3]
  rw [expand8 (fun i => F (![A0, B0, C1, D1, D2, E0, E2, E3] ∘ i.succAbove))] at h7
  rw [show ![A0, B0, C1, D1, D2, E0, E2, E3] ∘ (0 : Fin 8).succAbove = ![B0, C1, D1, D2, E0, E2, E3] by decide,
      show ![A0, B0, C1, D1, D2, E0, E2, E3] ∘ (1 : Fin 8).succAbove = ![A0, C1, D1, D2, E0, E2, E3] by decide,
      show ![A0, B0, C1, D1, D2, E0, E2, E3] ∘ (2 : Fin 8).succAbove = ![A0, B0, D1, D2, E0, E2, E3] by decide,
      show ![A0, B0, C1, D1, D2, E0, E2, E3] ∘ (3 : Fin 8).succAbove = ![A0, B0, C1, D2, E0, E2, E3] by decide,
      show ![A0, B0, C1, D1, D2, E0, E2, E3] ∘ (4 : Fin 8).succAbove = ![A0, B0, C1, D1, E0, E2, E3] by decide,
      show ![A0, B0, C1, D1, D2, E0, E2, E3] ∘ (5 : Fin 8).succAbove = ![A0, B0, C1, D1, D2, E2, E3] by decide,
      show ![A0, B0, C1, D1, D2, E0, E2, E3] ∘ (6 : Fin 8).succAbove = ![A0, B0, C1, D1, D2, E0, E3] by decide,
      show ![A0, B0, C1, D1, D2, E0, E2, E3] ∘ (7 : Fin 8).succAbove = ![A0, B0, C1, D1, D2, E0, E2] by decide] at h7
  rw [eq23 h, eq19 h, eq18 h, eq1 h, eq0 h] at h7
  obtain ⟨l0,u0⟩ := abs_le.mp (h.bound ![C0, B0, D0, E0, E1, E2, E3])
  obtain ⟨l1,u1⟩ := abs_le.mp (h.bound ![C0, B0, D0, D1, E1, E2, E3])
  obtain ⟨l2,u2⟩ := abs_le.mp (h.bound ![C0, B0, D0, D1, D2, E2, E3])
  obtain ⟨l3,u3⟩ := abs_le.mp (h.bound ![C0, B0, D0, D1, D2, D3, E3])
  obtain ⟨l4,u4⟩ := abs_le.mp (h.bound ![C0, B0, B1, D1, E1, E2, E3])
  obtain ⟨l5,u5⟩ := abs_le.mp (h.bound ![C0, B0, B1, D1, D2, E2, E3])
  obtain ⟨l6,u6⟩ := abs_le.mp (h.bound ![C0, B0, B1, B2, D2, E2, E3])
  obtain ⟨l7,u7⟩ := abs_le.mp (h.bound ![C0, C1, B1, D1, E1, E2, E3])
  obtain ⟨l8,u8⟩ := abs_le.mp (h.bound ![C0, C1, B1, D1, D2, E2, E3])
  obtain ⟨l9,u9⟩ := abs_le.mp (h.bound ![C0, C1, B1, B2, D2, E2, E3])
  obtain ⟨l10,u10⟩ := abs_le.mp (h.bound ![C0, C1, C2, B2, B3, D3, E3])
  obtain ⟨l11,u11⟩ := abs_le.mp (h.bound ![C0, C1, C2, C3, B3, D3, E3])
  obtain ⟨l12,u12⟩ := abs_le.mp (h.bound ![A0, B0, C0, C1, C2, D0, D3])
  obtain ⟨l13,u13⟩ := abs_le.mp (h.bound ![A0, B0, C0, C1, C2, E0, E3])
  obtain ⟨l14,u14⟩ := abs_le.mp (h.bound ![A0, B0, C0, C1, C2, D3, E3])
  obtain ⟨l15,u15⟩ := abs_le.mp (h.bound ![A0, B0, C1, C2, D0, D1, D3])
  obtain ⟨l16,u16⟩ := abs_le.mp (h.bound ![A0, B0, C1, C2, D1, D3, E3])
  obtain ⟨l17,u17⟩ := abs_le.mp (h.bound ![A0, B0, C1, C2, E0, E1, E3])
  obtain ⟨l18,u18⟩ := abs_le.mp (h.bound ![A0, B0, C1, C2, D1, E1, E3])
  obtain ⟨l19,u19⟩ := abs_le.mp (h.bound ![A0, B0, D0, D1, D2, D3, E0])
  obtain ⟨l20,u20⟩ := abs_le.mp (h.bound ![A0, B0, C1, D0, D1, D2, D3])
  obtain ⟨l21,u21⟩ := abs_le.mp (h.bound ![A0, B0, D1, D2, D3, E0, E2])
  obtain ⟨l22,u22⟩ := abs_le.mp (h.bound ![A0, B0, C1, D1, D2, D3, E2])
  obtain ⟨l23,u23⟩ := abs_le.mp (h.bound ![A0, B0, D1, D2, E0, E2, E3])
  obtain ⟨l24,u24⟩ := abs_le.mp (h.bound ![A0, B0, C1, D1, E0, E2, E3])
  obtain ⟨l25,u25⟩ := abs_le.mp (h.bound ![A0, B0, C1, D1, D2, E2, E3])
  apply abs_le.mpr
  constructor <;> linarith only [h0, h1, h2, h3, h4, h5, h6, h7, l0,u0, l1,u1, l2,u2, l3,u3, l4,u4, l5,u5, l6,u6, l7,u7, l8,u8, l9,u9, l10,u10, l11,u11, l12,u12, l13,u13, l14,u14, l15,u15, l16,u16, l17,u17, l18,u18, l19,u19, l20,u20, l21,u21, l22,u22, l23,u23, l24,u24, l25,u25]

set_option maxHeartbeats 1200000 in
theorem stair_basic : |readHalf F (stair 4 4 7)| ≤ 19*T := by
  have H := basic h
  simp only [stair,map_zero,map_add,map_smul,smul_eq_mul,smul_zero,add_zero,zero_add]
  repeat first | rw [X_basis] | rw [Y_basis] | rw [half_basis]
  norm_num
  have e0 : reindexRows (anchor 2) (pathX (pathX (pathX (pathY (pathY (pathY (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, B0, D0, E0, E1, E2, E3] := by decide
  have e1 : reindexRows (anchor 2) (pathX (pathX (pathY (pathX (pathY (pathY (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, B0, D0, D1, E1, E2, E3] := by decide
  have e2 : reindexRows (anchor 2) (pathX (pathX (pathY (pathY (pathX (pathY (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, B0, D0, D1, D2, E2, E3] := by decide
  have e3 : reindexRows (anchor 2) (pathX (pathX (pathY (pathY (pathY (pathX (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, B0, D0, D1, D2, D3, E3] := by decide
  have e4 : reindexRows (anchor 2) (pathX (pathY (pathX (pathX (pathY (pathY (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, B0, B1, D1, E1, E2, E3] := by decide
  have e5 : reindexRows (anchor 2) (pathX (pathY (pathX (pathY (pathX (pathY (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, B0, B1, D1, D2, E2, E3] := by decide
  have e6 : reindexRows (anchor 2) (pathX (pathY (pathX (pathY (pathY (pathX (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, B0, B1, D1, D2, D3, E3] := by decide
  have e7 : reindexRows (anchor 2) (pathX (pathY (pathY (pathX (pathX (pathY (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, B0, B1, B2, D2, E2, E3] := by decide
  have e8 : reindexRows (anchor 2) (pathX (pathY (pathY (pathX (pathY (pathX (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, B0, B1, B2, D2, D3, E3] := by decide
  have e9 : reindexRows (anchor 2) (pathX (pathY (pathY (pathY (pathX (pathX (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, B0, B1, B2, B3, D3, E3] := by decide
  have e10 : reindexRows (anchor 2) (pathY (pathX (pathX (pathX (pathY (pathY (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, C1, B1, D1, E1, E2, E3] := by decide
  have e11 : reindexRows (anchor 2) (pathY (pathX (pathX (pathY (pathX (pathY (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, C1, B1, D1, D2, E2, E3] := by decide
  have e12 : reindexRows (anchor 2) (pathY (pathX (pathX (pathY (pathY (pathX (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, C1, B1, D1, D2, D3, E3] := by decide
  have e13 : reindexRows (anchor 2) (pathY (pathX (pathY (pathX (pathX (pathY (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, C1, B1, B2, D2, E2, E3] := by decide
  have e14 : reindexRows (anchor 2) (pathY (pathX (pathY (pathX (pathY (pathX (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, C1, B1, B2, D2, D3, E3] := by decide
  have e15 : reindexRows (anchor 2) (pathY (pathX (pathY (pathY (pathX (pathX (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, C1, B1, B2, B3, D3, E3] := by decide
  have e16 : reindexRows (anchor 2) (pathY (pathY (pathX (pathX (pathX (pathY (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, C1, C2, B2, D2, E2, E3] := by decide
  have e17 : reindexRows (anchor 2) (pathY (pathY (pathX (pathX (pathY (pathX (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, C1, C2, B2, D2, D3, E3] := by decide
  have e18 : reindexRows (anchor 2) (pathY (pathY (pathX (pathY (pathX (pathX (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, C1, C2, B2, B3, D3, E3] := by decide
  have e19 : reindexRows (anchor 2) (pathY (pathY (pathY (pathX (pathX (pathX (fun _ => (0,0) : Path 1 1 1))))))) = ![C0, C1, C2, C3, B3, D3, E3] := by decide
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]
  convert H using 2
  ring

end
end ProductVolume.Singular.Three

namespace ProductVolume.Singular
noncomputable section
theorem Table.three (q : ℕ) {G : Path 5 (q+4) (q+7) → ℝ} {T : ℝ} (t : 0 ≤ T) (h : Table G T) :
    |readHalf G (stair 4 (q+4) (q+7))| ≤ (((q+6).choose 3 : ℝ) - 1) * T := by
  induction q with
  | zero =>
    convert Three.stair_basic h using 2
    norm_num [Nat.choose]
  | succ q ih =>
    exact Table.grow (p := 2) (q := q+3) (n := q+6) t (by omega) h (ih h.step)

theorem upper_three {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {q : ℕ}
    (a : Hom X 3) (b : Hom Y (q+3)) :
    ‖times (by omega) a b‖ ≤ (((3+(q+3)).choose 3 : ℝ) - 1) * ‖a‖ * ‖b‖ := by
  refine upper_transfer a b ?_ ?_
  · have E : (20:ℝ) ≤ ((3+(q+3)).choose 3 : ℝ) := by
      exact_mod_cast (show 20 ≤ (3+(q+3)).choose 3 from
        Nat.choose_le_choose 3 (show 6 ≤ 3+(q+3) by omega))
    linarith
  · intro T t
    rw [show 3+(q+3) = q+6 by omega]
    exact fun _ h => Table.three q t h

end
end ProductVolume.Singular
