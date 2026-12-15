module

public import Matrices.SieveHalfMultiplicity
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

namespace Matrices

open Polynomial Finset

variable {K : Type*} [Field K] {p I D : ℕ}

noncomputable def sieveBlock (p : ℕ) (u : Fin I × Fin D → K) : K[X] :=
  ∑ a, C (u a) * X ^ (p * a.1.val + a.2.val)

lemma sieveBlock_degree (p : ℕ) (u : Fin I × Fin D → K) :
    (sieveBlock p u).natDegree ≤ p * I + D := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add, natDegree_X_pow]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ a.1.isLt.le) a.2.isLt.le

lemma sieveBlock_coeff (hp : D ≤ p) (u : Fin I × Fin D → K) (a : Fin I × Fin D) :
    (sieveBlock p u).coeff (p*a.1.val+a.2.val) = u a := by
  have hp0 : 0 < p := lt_of_lt_of_le (Nat.zero_lt_of_lt a.2.isLt) hp
  rw [sieveBlock, finsetSum_coeff, sum_eq_single_of_mem a (mem_univ _) ?_, coeff_C_mul_X_pow,
    ite_eq_left rfl]
  intro b _ hba
  rw [coeff_C_mul_X_pow]
  apply ite_eq_right
  intro he
  have ha := congrArg (fun n => n%p) he
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (a.2.isLt.trans_le hp),
    Nat.mod_eq_of_lt (b.2.isLt.trans_le hp)] at ha
  have ht := Nat.eq_of_mul_eq_mul_left hp0
    (show p*a.1.val=p*b.1.val by omega)
  exact hba (Prod.ext (Fin.ext ht.symm) (Fin.ext ha.symm))

lemma sieveBlock_ne (hp : D ≤ p) {u : Fin I × Fin D → K} (hu : u ≠ 0) :
    sieveBlock p u ≠ 0 := by
  intro he
  apply hu
  funext a
  rw [← sieveBlock_coeff hp u a, he, coeff_zero, Pi.zero_apply]

variable [CharP K p]

lemma sieve_derivative_p (i n : ℕ) (Q : K[X]) :
    derivative^[n] (X ^ (p*i) * Q) = X ^ (p*i) * derivative^[n] Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, derivative_mul, derivative_X_pow,
      Nat.cast_mul, CharP.cast_eq_zero K p, zero_mul, map_zero, zero_mul, zero_mul, zero_add,
      Function.iterate_succ_apply']

lemma sieveBlock_zero_derivative (u : Fin I × Fin D → K) :
    derivative^[D] (sieveBlock p u) = 0 := by
  rw [sieveBlock, iterate_derivative_sum]
  refine sum_eq_zero fun a _ => ?_
  rw [iterate_derivative_C_mul, pow_add, sieve_derivative_p, iterate_derivative_eq_zero
    (by rw [natDegree_X_pow]; exact a.2.isLt), mul_zero, mul_zero]

end Matrices
