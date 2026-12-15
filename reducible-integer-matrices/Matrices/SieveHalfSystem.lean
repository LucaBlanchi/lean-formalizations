module

public import Matrices.SieveHalfNormalized
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace Matrices

open Polynomial Finset

variable {K : Type*} [Field K] {I D M : ℕ}

theorem sieve_system (F : K[X]) (e : ℕ)
    (h : M * (I + D + M * F.natDegree + 1) < 2 * (I * D)) :
    ∃ u v : Fin I × Fin D → K, (u ≠ 0 ∨ v ≠ 0) ∧ ∀ j < M, ∀ x : K,
      (∑ a, u a * (sieveRow F 0 j a).eval x) +
        (∑ a, v a * (sieveRow F e j a).eval x) = 0 := by
  let L := I + D + M * F.natDegree
  let A := Fin I × Fin D
  let G (j : ℕ) : A ⊕ A → K[X] := Sum.elim (sieveRow F 0 j) (sieveRow F e j)
  have hg (j : ℕ) (hj : j < M) (b : A ⊕ A) : (G j b).natDegree ≤ L := by
    have hh := Nat.add_le_add_left (Nat.mul_le_mul_right F.natDegree hj.le) (I + D)
    cases b with
    | inl a => exact (sieveRow_degree F 0 j a).trans hh
    | inr a => exact (sieveRow_degree F e j a).trans hh
  let W (b : A ⊕ A) (t : Fin M × Fin (L+1)) := (G t.1.val b).coeff t.2.val
  have hn : ¬ LinearIndependent K W := by
    intro hi
    have hh := hi.fintype_card_le_finrank
    simp only [A, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_sum, L] at hh
    omega
  obtain ⟨c,hc,b,hb⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨fun a => c (.inl a), fun a => c (.inr a), ?_, fun j hj x => ?_⟩
  · cases b with
    | inl a => exact Or.inl fun he => hb (congrFun he a)
    | inr a => exact Or.inr fun he => hb (congrFun he a)
  have hz : ∑ b, C (c b) * G j b = 0 := by
    ext d
    rw [finsetSum_coeff, coeff_zero]
    simp only [coeff_C_mul]
    by_cases hd : d ≤ L
    · have h' := congrFun hc (⟨j,hj⟩, ⟨d,Nat.lt_succ_of_le hd⟩)
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, W] using h'
    · exact sum_eq_zero fun b _ => by
        rw [coeff_eq_zero_of_natDegree_lt ((hg j hj b).trans_lt (not_le.mp hd)), mul_zero]
  have hev := congrArg (eval x) hz
  simpa only [eval_add, eval_finsetSum, eval_mul, eval_C, eval_zero, Fintype.sum_sum_type, G,
    Sum.elim_inl, Sum.elim_inr] using hev
end Matrices
