module

public import Matrices.FlagLatticeHeight
public import Matrices.FlagDimension
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section


namespace Matrices

variable {r : ℕ}

theorem upperPair_sum {M : Type*} [AddCommMonoid M] (f : Fin r → Fin r → M) :
    (∑ a : UpperPair r, f a.val.1 a.val.2) = ∑ i, ∑ j with i < j, f i j :=
  congrArg Multiplicative.toAdd (upperPair_product (fun i j => Multiplicative.ofAdd (f i j)))

theorem weakUpperPair_sum {M : Type*} [AddCommMonoid M] (f : Fin r → Fin r → M) :
    (∑ a : WeakUpperPair r, f a.val.1 a.val.2) =
      (∑ i, f i i) + ∑ a : UpperPair r, f a.val.1 a.val.2 := by
  rw [← Finset.sum_subtype (p := fun a : Fin r × Fin r => a.1 ≤ a.2)
    (Finset.univ.filter (fun a => a.1 ≤ a.2)) (by simp) (fun a => f a.1 a.2),
    Finset.sum_filter, Fintype.sum_prod_type, upperPair_sum]
  have split (i j : Fin r) : (if i ≤ j then f i j else 0) =
      (if i = j then f i j else 0) + (if i < j then f i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.le]
    · simp [h]
    · simp [h.not_ge, h.ne', h.not_gt]
  simp only [split, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_filter]

theorem flagLatticeSpace_finrank (m : Fin r → ℕ) :
    Module.finrank ℝ (FlagLatticeSpace m) =
      (∑ i, (m i)^2) + ∑ a : UpperPair r, m a.val.1 * m a.val.2 := by
  unfold FlagLatticeSpace
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  simpa only [sq] using weakUpperPair_sum (fun i j => m i * m j)

theorem flagLatticeSpace_finrank_sub (m : Fin r → ℕ) :
    Module.finrank ℝ (FlagLatticeSpace m) =
      (∑ i, m i)^2 - ∑ a : UpperPair r, m a.val.1 * m a.val.2 := by
  rw [flagLatticeSpace_finrank, upperPair_sum (fun i j => m i * m j)]
  exact flag_count_dimension m

end Matrices
