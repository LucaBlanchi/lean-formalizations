module

public import Matrices.SieveHalfBlock
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Matrices

open Polynomial Finset

variable {K : Type*} [Field K]

noncomputable def sieveNumerator (F Q : K[X]) (e : ℕ) : ℕ → K[X]
  | 0 => Q
  | j+1 => F * derivative (sieveNumerator F Q e j) +
      C ((e:K) - (j:K)) * (derivative F * sieveNumerator F Q e j)

lemma sieveNumerator_degree (F Q : K[X]) (e j : ℕ) :
    (sieveNumerator F Q e j).natDegree ≤ Q.natDegree + j * F.natDegree := by
  induction j with
  | zero => simp [sieveNumerator]
  | succ j ih =>
    rw [sieveNumerator, Nat.succ_mul]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have := natDegree_derivative_le (sieveNumerator F Q e j)
      omega
    · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
      have := natDegree_derivative_le F
      omega

private lemma sieve_pow_derivative (F : K[X]) (e : ℕ) :
    F * derivative (F^e) = C (e:K) * derivative F * F^e := by
  cases e with
  | zero => simp
  | succ e => rw [derivative_pow, Nat.add_sub_cancel, pow_succ]; ring

lemma sieveNumerator_spec (F Q : K[X]) (e j : ℕ) :
    F^j * derivative^[j] (Q * F^e) = sieveNumerator F Q e j * F^e := by
  induction j with
  | zero => simp [sieveNumerator]
  | succ j ih =>
    have hd := congrArg derivative ih
    rw [derivative_mul, derivative_mul] at hd
    rw [Function.iterate_succ_apply', pow_succ, sieveNumerator, map_sub]
    linear_combination F * hd - derivative^[j] (Q * F^e) * sieve_pow_derivative F j +
      sieveNumerator F Q e j * sieve_pow_derivative F e - C (j:K) * derivative F * ih

variable {p I D : ℕ} [CharP K p]

noncomputable def sieveRow (F : K[X]) (e j : ℕ) (a : Fin I × Fin D) : K[X] :=
  X ^ a.1.val * sieveNumerator F (X ^ a.2.val) e j

lemma sieveRow_degree (F : K[X]) (e j : ℕ) (a : Fin I × Fin D) :
    (sieveRow F e j a).natDegree ≤ I + D + j * F.natDegree := by
  refine natDegree_mul_le.trans ?_
  have h := sieveNumerator_degree F (X ^ a.2.val) e j
  rw [natDegree_X_pow] at h ⊢
  omega

lemma sieveRow_eval (F : K[X]) (e j : ℕ) (u : Fin I × Fin D → K)
    {x : K} (hx : x^p = x) (hF : F.eval x ^ e = 1) :
    F.eval x ^ j * (derivative^[j] (sieveBlock p u * F^e)).eval x =
      ∑ a, u a * (sieveRow F e j a).eval x := by
  rw [sieveBlock, sum_mul, iterate_derivative_sum, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [pow_add, mul_assoc, mul_assoc, iterate_derivative_C_mul, sieve_derivative_p,
    eval_mul, eval_C, eval_mul, eval_pow, eval_X, pow_mul, hx, sieveRow, eval_mul, eval_pow, eval_X]
  have hu := congrArg (eval x) (sieveNumerator_spec F (X ^ a.2.val) e j)
  rw [eval_mul, eval_pow, eval_mul, eval_pow, hF, mul_one] at hu
  rw [← hu]
  ring

end Matrices
