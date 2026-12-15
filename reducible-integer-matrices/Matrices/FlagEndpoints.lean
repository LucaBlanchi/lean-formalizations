module

public import Matrices.FlagWeightedLower

@[expose] public section


namespace Matrices
open Module

variable {n r : ℕ} (F : Fin r → RatSpace n)

/-- Add the zero space and the whole space to an interior flag. -/
noncomputable def flagEndpoints : Fin (r+2) → RatSpace n :=
  Fin.snoc (Fin.cons ⊥ F : Fin (r+1) → RatSpace n) ⊤

@[simp] theorem flagEndpoints_zero : flagEndpoints F 0 = ⊥ := by simp [flagEndpoints]
@[simp] theorem flagEndpoints_last : flagEndpoints F (Fin.last (r+1)) = ⊤ := by simp [flagEndpoints]
@[simp] theorem flagEndpoints_inner (i : Fin r) : flagEndpoints F i.succ.castSucc = F i := by
  rw [flagEndpoints, Fin.snoc_castSucc, Fin.cons_succ]

theorem flagEndpoints_injective :
    Function.Injective (flagEndpoints (n := n) (r := r)) := by
  intro F G he
  funext i
  rw [← flagEndpoints_inner F i, ← flagEndpoints_inner G i, he]

variable {m : Fin (r+1) → ℕ} (hs : flagSteps m ⊥ F)
include hs

theorem flagEndpoints_monotone : Monotone (flagEndpoints F) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  cases i using Fin.lastCases with
  | last => rw [Fin.succ_last, flagEndpoints_last]; exact le_top
  | cast i =>
    rw [← Fin.castSucc_succ, flagEndpoints_inner]
    unfold flagEndpoints
    rw [Fin.snoc_castSucc]
    exact (hs i).1

theorem flagEndpoints_rank (hn : ∑ i, m i = n) (i : Fin (r+1)) :
    finrank ℚ (flagEndpoints F i.succ) =
      finrank ℚ (flagEndpoints F i.castSucc) + m i := by
  have he (j : Fin r) : finrank ℚ (flagEndpoints F j.succ.castSucc) =
      finrank ℚ (flagEndpoints F j.castSucc.castSucc) + m j.castSucc := by
    rw [flagEndpoints_inner, flagEndpoints, Fin.snoc_castSucc]
    exact (hs j).2
  cases i using Fin.lastCases with
  | cast i => rw [← Fin.castSucc_succ]; exact he i
  | last =>
    rw [Fin.succ_last, flagEndpoints_last, finrank_top, finrank_pi, Fintype.card_fin]
    let f := fun j : Fin (r+1) => finrank ℚ (flagEndpoints F j.castSucc)
    have h₀ : f 0 = 0 := by unfold f; rw [Fin.castSucc_zero, flagEndpoints_zero, finrank_bot]
    have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
    have h₁ (j : Fin r) : f j.succ = f j.castSucc + m j.castSucc := he j
    simp only [h₀, zero_add, h₁, Finset.sum_add_distrib] at h
    rw [Fin.sum_univ_castSucc] at hn
    change n = f (Fin.last r) + _
    omega

end Matrices
