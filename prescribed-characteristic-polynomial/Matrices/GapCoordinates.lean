module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Positivity

@[expose] public section


namespace Matrices

noncomputable section

/-- §2. Sum of the logarithmic diagonal entries and successive differences. -/
def gapLinear (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ × (Fin n → ℝ) where
  toFun x := (∑ i, x i, fun i => x i.succ - x i.castSucc)
  map_add' x y := by
    apply Prod.ext
    · change (∑ i, (x i + y i)) = (∑ i, x i) + ∑ i, y i
      rw [Finset.sum_add_distrib]
    · funext i
      exact add_sub_add_comm _ _ _ _
  map_smul' c x := by
    apply Prod.ext
    · change (∑ i, c • x i) = c • ∑ i, x i
      rw [Finset.smul_sum]
    · funext i
      exact (smul_sub c _ _).symm

theorem gapLinear_injective (n : ℕ) : Function.Injective (gapLinear n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hsum : ∑ i, x i = 0 := congrArg Prod.fst hx
  have hgap (i : Fin n) : x i.succ - x i.castSucc = 0 := congrFun (congrArg Prod.snd hx) i
  have hconst (j : Fin (n+1)) : x j = x 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => exact (sub_eq_zero.mp (hgap i)).trans ih
  have hx0 : x 0 = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => hconst i), Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (by positivity)
  exact funext fun j => (hconst j).trans hx0

/-- Changing variables to gaps and total log determinant is invertible. -/
def gapCoordinates (n : ℕ) : (Fin (n+1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin n → ℝ) :=
  LinearEquiv.ofInjectiveOfFinrankEq (gapLinear n) (gapLinear_injective n)
    (by simp [Module.finrank_prod, Nat.add_comm])

@[simp] theorem gapCoordinates_total {n : ℕ} (x : Fin (n+1) → ℝ) :
    (gapCoordinates n x).1 = ∑ i, x i := rfl

@[simp] theorem gapCoordinates_gap {n : ℕ} (x : Fin (n+1) → ℝ) (i : Fin n) :
    (gapCoordinates n x).2 i = x i.succ - x i.castSucc := rfl

end

end Matrices
