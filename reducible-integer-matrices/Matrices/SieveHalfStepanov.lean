module

public import Matrices.SieveHalfSystem

@[expose] public section

namespace Matrices

open Polynomial Finset

variable {K : Type*} [Field K] {p I D M e : ℕ}

lemma sieve_multiplicity_bound {P : K[X]} (S : Finset K)
    (h : ∀ x ∈ S, M ≤ P.rootMultiplicity x) : S.card * M ≤ P.natDegree := by
  classical
  calc
    _ = ∑ _x ∈ S, M := by simp
    _ ≤ ∑ x ∈ S, P.roots.count x := sum_le_sum fun x hx => by rw [count_roots]; exact h x hx
    _ ≤ ∑ x ∈ S ∪ P.roots.toFinset, P.roots.count x :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (by simp)
    _ = P.roots.card := Multiset.sum_count_eq_card (by
      intro x hx
      exact mem_union_right _ (Multiset.mem_toFinset.mpr hx))
    _ ≤ _ := P.card_roots'

variable [CharP K p]

lemma sieve_high_order {P : K[X]} {x : K} (hP : P ≠ 0) (hM : M ≤ p)
    (h : ∀ j < M, (derivative^[j] P).eval x = 0) : M ≤ P.rootMultiplicity x := by
  cases M with
  | zero => exact Nat.zero_le _
  | succ n =>
    refine lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors'
      hP (fun j hj => h j (Nat.lt_succ_iff.mpr hj)) ?_
    intro j hj hj0
    apply mem_nonZeroDivisors_of_ne_zero
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- Stepanov's auxiliary polynomial bound, prior to choosing parameters. -/
theorem sieve_stepanov {F : K[X]} {y : K} (hy : F.rootMultiplicity y = 1)
    (hp : 0 < p) (hD : D ≤ e) (he : e + D ≤ p) (hM : M ≤ p)
    (h : M * (I + D + M * F.natDegree + 1) < 2 * (I * D))
    (S : Finset K) (hS : ∀ x ∈ S, x^p = x ∧ F.eval x ≠ 0 ∧ F.eval x ^ e = 1) :
    S.card * M ≤ p * I + D + e * F.natDegree := by
  obtain ⟨u,v,huv,hs⟩ := sieve_system F e h
  let P := sieveBlock p u + sieveBlock p v * F^e
  have hn : P ≠ 0 := sieve_auxiliary_ne hD he hy (sieveBlock_zero_derivative u)
    (sieveBlock_zero_derivative v) (huv.imp (sieveBlock_ne (by omega))
      (sieveBlock_ne (by omega))) hp
  have hd : P.natDegree ≤ p * I + D + e * F.natDegree := by
    refine (natDegree_add_le _ _).trans (max_le
      ((sieveBlock_degree p u).trans (Nat.le_add_right _ _)) ?_)
    apply natDegree_mul_le.trans
    rw [natDegree_pow]
    exact Nat.add_le_add_right (sieveBlock_degree p v) _
  refine le_trans (sieve_multiplicity_bound (P := P) S ?_) hd
  intro x hx
  obtain ⟨hx',hx0,hxe⟩ := hS x hx
  apply sieve_high_order hn hM
  intro j hj
  have hu := sieveRow_eval F 0 j u hx' (pow_zero _)
  rw [pow_zero, mul_one] at hu
  have hv := sieveRow_eval F e j v hx' hxe
  have hh := hs j hj x
  rw [← hu, ← hv, ← mul_add] at hh
  have hlin : derivative^[j] P = derivative^[j] (sieveBlock p u) +
      derivative^[j] (sieveBlock p v * F^e) := by
    simp only [P, ← Module.End.pow_apply, map_add]
  rw [hlin, eval_add]
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hx0)

end Matrices
