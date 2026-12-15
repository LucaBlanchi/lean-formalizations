module

public import Matrices.GradedInvariant
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

@[expose] public section


namespace Matrices
open Module Submodule Finset

variable {K V ι : Type*} [CommRing K] [Nontrivial K] [AddCommGroup V] [Module K V]
    [Fintype ι] {b : ι → V}

theorem finrank_prefix_span (hb : LinearIndependent K b) (level : ι → ℕ) (k : ℕ) :
    finrank K (span K (b '' {j | level j < k})) = Fintype.card {j // level j < k} := by
  have he : b '' {j | level j < k} = Set.range (fun j : {j // level j < k} => b j.val) := by
    ext x
    simp
  rw [he]
  exact finrank_span_eq_card (hb.comp _ Subtype.val_injective)

theorem gradedFlag_finrank (u : Basis ι K V) (level : ι → ℕ) (k : ℕ) :
    finrank K (gradedFlag u level k) = Fintype.card {j // level j < k} :=
  finrank_prefix_span u.linearIndependent level k

variable {r : ℕ} {level : ι → Fin r} {P : Fin (r+1) → Submodule K V}

theorem flag_prefix_rank (hb : LinearIndependent K b)
    (hp : ∀ i : Fin (r+1), span K (b '' {j | (level j).val < i.val}) = P i) (i : Fin (r+1)) :
    finrank K (P i) = Fintype.card {j // (level j).val < i.val} := by
  rw [← hp i]
  exact finrank_prefix_span hb (fun j => (level j).val) i.val

/-- The number of basis columns at a level is the corresponding rank jump. -/
theorem flag_level_card (hb : LinearIndependent K b)
    (hp : ∀ i : Fin (r+1), span K (b '' {j | (level j).val < i.val}) = P i) (i : Fin r) :
    Fintype.card {j // level j = i} = finrank K (P i.succ) - finrank K (P i.castSucc) := by
  rw [flag_prefix_rank hb hp, flag_prefix_rank hb hp]
  simp only [Fin.val_succ, Fin.val_castSucc, Fintype.card_subtype]
  have h := card_filter_add_card_filter_not
    (s := univ.filter fun j => (level j).val < i.val + 1) (fun j => level j = i)
  have he : ((univ.filter fun j => (level j).val < i.val + 1).filter fun j => level j = i) =
      univ.filter (fun j => level j = i) := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    omega
  have hl : ((univ.filter fun j => (level j).val < i.val + 1).filter fun j => level j ≠ i) =
      univ.filter (fun j => (level j).val < i.val) := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    omega
  rw [he, hl] at h
  exact Nat.eq_sub_of_add_eq h

end Matrices
