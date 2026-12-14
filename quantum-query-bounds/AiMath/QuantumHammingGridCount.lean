module

public import AiMath.QuantumHammingTransportSupport
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

/-- A translated integer grid has at most length+1 points in a closed interval. -/
theorem integer_interval_card_le {a b : ℝ} (hab : a ≤ b) :
    ((Finset.Icc (⌈a⌉ : ℤ) (⌊b⌋ : ℤ)).card : ℝ) ≤ b-a+1 := by
  by_cases h : (⌈a⌉ : ℤ) ≤ ⌊b⌋
  · have hc := Int.card_Icc_of_le (⌈a⌉ : ℤ) (⌊b⌋ : ℤ) (show (⌈a⌉ : ℤ) ≤ ⌊b⌋+1 by omega)
    have he : ((Finset.Icc (⌈a⌉ : ℤ) (⌊b⌋ : ℤ)).card : ℝ) =
        (⌊b⌋ : ℤ)+1-(⌈a⌉ : ℤ) := by exact_mod_cast hc
    rw [he]
    linarith [Int.le_ceil a,Int.floor_le b]
  · have he : Finset.Icc (⌈a⌉ : ℤ) (⌊b⌋ : ℤ) = ∅ :=
      Finset.Icc_eq_empty_of_lt (by omega)
    rw [he]
    simp only [Finset.card_empty,Nat.cast_zero]
    linarith

def shiftedGridIndices (N : ℕ) (a b σ : ℝ) : Finset (Fin N) :=
  Finset.univ.filter (fun j => a ≤ (j.val : ℝ)+σ ∧ (j.val : ℝ)+σ ≤ b)

def gridIntegerEmbedding (N : ℕ) : Fin N ↪ ℤ where
  toFun j := j.val
  inj' := by
    intro j k h
    apply Fin.ext
    change (j.val : ℤ)=(k.val : ℤ) at h
    exact_mod_cast h

/-- The counting estimate is independent of the ambient grid size and shift. -/
theorem shiftedGridIndices_card_le {N : ℕ} {a b σ : ℝ} (hab : a ≤ b) :
    ((shiftedGridIndices N a b σ).card : ℝ) ≤ b-a+1 := by
  let S := shiftedGridIndices N a b σ
  have hsub : S.map (gridIntegerEmbedding N) ⊆
      Finset.Icc (⌈a-σ⌉ : ℤ) (⌊b-σ⌋ : ℤ) := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hz
    have hjband := (Finset.mem_filter.mp hj).2
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.ceil_le.mpr
      change a-σ ≤ ((j.val : ℤ) : ℝ)
      norm_cast
      linarith [hjband.1]
    · apply Int.le_floor.mpr
      change ((j.val : ℤ) : ℝ) ≤ b-σ
      norm_cast
      linarith [hjband.2]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_map] at hc
  have hr : (S.card : ℝ) ≤ ((Finset.Icc (⌈a-σ⌉ : ℤ) (⌊b-σ⌋ : ℤ)).card : ℝ) :=
    by exact_mod_cast hc
  have hi := integer_interval_card_le (show a-σ ≤ b-σ by linarith)
  dsimp [S] at hr
  linarith

#print axioms integer_interval_card_le
#print axioms shiftedGridIndices_card_le
end
end AiMath.Quantum.Hamming
