module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section

namespace Matrices

open Polynomial

noncomputable def sieveResultant (P : ℤ[X]) : ℤ :=
  resultant P (derivative P) P.natDegree (derivative P).natDegree

theorem sieve_simple_map {K : Type*} [Field K] [IsAlgClosed K]
    (P : ℤ[X]) (h : 0 < P.natDegree) {d : K} (hd : d ≠ 0)
    (hL : (P.leadingCoeff:K) ≠ 0) (hR : (sieveResultant P:K) ≠ 0) :
    ∃ y : K, (C d * P.map (Int.castRingHom K)).rootMultiplicity y = 1 := by
  let f := Int.castRingHom K
  let F := P.map f
  have hn : F.natDegree = P.natDegree := by
    refine le_antisymm natDegree_map_le (le_natDegree_of_ne_zero ?_)
    rw [coeff_map]
    exact hL
  have hF : F ≠ 0 := by intro hf; simp [hf] at hn; omega
  have hg : F.degree ≠ 0 := by rw [degree_eq_natDegree hF, hn]; exact_mod_cast h.ne'
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root F hg
  have hy0 : F.eval y = 0 := hy
  have hdy : (derivative F).eval y ≠ 0 := by
    intro hy'
    obtain ⟨U,V,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant P (derivative P)
      le_rfl le_rfl (Or.inl h.ne')
    have h' := congrArg (fun Q => eval y (Q.map f)) he
    change eval y ((P * U + derivative P * V).map f) =
      eval y ((C (sieveResultant P)).map f) at h'
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      eval_add, eval_mul, eval_mul, eval_C, ← derivative_map, hy0, hy', zero_mul,
      zero_mul, zero_add] at h'
    exact hR h'.symm
  have hf : C d * F ≠ 0 := mul_ne_zero (C_ne_zero.mpr hd) hF
  have hr : IsRoot (C d * F) y := by rw [IsRoot, eval_mul, hy0, mul_zero]
  refine ⟨y, Nat.le_antisymm (le_of_not_gt ?_) ((rootMultiplicity_pos hf).mpr hr)⟩
  intro hm
  have hh := ((one_lt_rootMultiplicity_iff_isRoot hf).mp hm).2
  rw [IsRoot, derivative_C_mul, eval_mul, eval_C] at hh
  exact mul_ne_zero hd hdy hh

end Matrices
