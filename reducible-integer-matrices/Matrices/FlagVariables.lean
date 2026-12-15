module

public import Matrices.SeparationDependence
public import Mathlib.Basic.Real.Basic

@[expose] public section


namespace Matrices

variable {r : ℕ}

abbrev FlagBlock (m : Fin r → ℕ) (a : UpperPair r) :=
  Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) ℝ ×
  Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) ℤ

abbrev FlagVariables (m : Fin r → ℕ) := ∀ a : UpperPair r, FlagBlock m a

variable {m : Fin r → ℕ} (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ)
    (x : FlagVariables m)

noncomputable def blockShear : BlockFamily m ℝ := fun i j =>
  if h : i < j then (x ⟨(i,j), h⟩).1
  else if e : i = j then e ▸ (1 : Matrix (Fin (m i)) (Fin (m i)) ℝ) else 0

noncomputable def blockEntries : BlockFamily m ℝ := fun i j =>
  if h : i < j then (x ⟨(i,j), h⟩).2.map (Int.cast : ℤ → ℝ)
  else if e : i = j then e ▸ B i else 0

@[simp] theorem blockShear_diag (i : Fin r) : blockShear x i i = 1 := by
  simp [blockShear]

@[simp] theorem blockEntries_diag (i : Fin r) : blockEntries B x i i = B i := by
  simp [blockEntries]

theorem blockShear_zero (i j : Fin r) (h : j < i) : blockShear x i j = 0 := by
  simp [blockShear, h.not_gt, h.ne']

theorem blockEntries_zero (i j : Fin r) (h : j < i) : blockEntries B x i j = 0 := by
  simp [blockEntries, h.not_gt, h.ne']

theorem blockShear_upper (i j : Fin r) (h : i < j) :
    blockShear x i j = (x ⟨(i,j), h⟩).1 := by
  simp [blockShear, h]

theorem blockEntries_upper (i j : Fin r) (h : i < j) :
    blockEntries B x i j = (x ⟨(i,j), h⟩).2.map (Int.cast : ℤ → ℝ) := by
  simp [blockEntries, h]

theorem agreeBelow_update (a : UpperPair r) (y : FlagBlock m a) {d : ℕ} (hd : d ≤ separation a) :
    AgreeBelow (blockShear (Function.update x a y)) (blockEntries B (Function.update x a y))
      (blockShear x) (blockEntries B x) d := by
  intro i j hij h
  rcases hij.eq_or_lt with rfl | hij
  · simp
  have hn : (⟨(i,j), hij⟩ : UpperPair r) ≠ a :=
    fun he => (h.trans_le hd).ne (congrArg separation he)
  rw [blockShear_upper _ i j hij, blockEntries_upper _ _ i j hij,
    Function.update_of_ne hn, blockShear_upper _ i j hij, blockEntries_upper _ _ i j hij]
  exact ⟨rfl, rfl⟩

end Matrices
