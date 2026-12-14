module

public import AiMath.LittlewoodModel
public import AiMath.LittlewoodSparseReversal

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped BigOperators

noncomputable def squareWindow (p : ℤ[X]) (N : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (N+1), p.coeff i^2

/-- The central coefficient of p times its ambient reversal is the squared
Euclidean norm of the coefficient window 0..N. -/
theorem coeff_mul_reflect_self (p : ℤ[X]) (N : ℕ) :
    (p*reflect N p).coeff N=squareWindow p N := by
  unfold squareWindow
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i*(reflect N p).coeff j)]
  apply Finset.sum_congr rfl
  intro i hi
  have hiN : i≤N := by have := Finset.mem_range.mp hi; omega
  rw [coeff_reflect,revAt_le (by omega),Nat.sub_sub_self hiN,pow_two]

theorem reciprocal_identity_squareWindow (p q : ℤ[X]) (N : ℕ)
    (h : p*reflect N p=q*reflect N q) : squareWindow p N=squareWindow q N := by
  have hc := congrArg (fun f : ℤ[X] => f.coeff N) h
  simpa only [coeff_mul_reflect_self] using hc

theorem reflect_squareWindow (p : ℤ[X]) (N : ℕ) :
    squareWindow (reflect N p) N=squareWindow p N := by
  rw [← coeff_mul_reflect_self,reflect_reflect,mul_comm,coeff_mul_reflect_self]

theorem unit_squareWindow (p : ℤ[X]) (N : ℕ) (s : ℤ) (hs : s*s=1) :
    squareWindow (C s*p) N=squareWindow p N := by
  unfold squareWindow
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_C_mul,mul_pow,show s^2=1 by simpa only [pow_two] using hs,one_mul]

theorem signPolynomial_squareWindow {N : ℕ} (v : Fin N → Bool) :
    squareWindow (signPolynomial v) N=(N+1:ℤ) := by
  unfold squareWindow
  calc
    _ = ∑ _i ∈ Finset.range (N+1), (1:ℤ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hiN : i≤N := by have := Finset.mem_range.mp hi; omega
      have hs : (signPolynomial v).coeff i=1 ∨ (signPolynomial v).coeff i= -1 := by
        by_cases hlt : i<N
        · exact (signPolynomial_spec v).2.1 i hlt
        · have heq : i=N := by omega
          exact Or.inl (heq.symm ▸ (signPolynomial_spec v).1)
      rcases hs with h | h <;> rw [h] <;> norm_num
    _ = _ := by simp

theorem difference_squareWindow (p q : ℤ[X]) (N : ℕ)
    (hp : squareWindow p N=(N+1:ℤ)) (hq : squareWindow q N=(N+1:ℤ)) :
    squareWindow (q-p) N≤4*(N+1:ℤ) := by
  have hpF : (∑ i : Fin (N+1), p.coeff i.val*p.coeff i.val)=(N+1:ℤ) := by
    rw [← Finset.sum_range (fun i => p.coeff i*p.coeff i)]
    simpa only [squareWindow,pow_two] using hp
  have hqF : (∑ i : Fin (N+1), q.coeff i.val*q.coeff i.val)=(N+1:ℤ) := by
    rw [← Finset.sum_range (fun i => q.coeff i*q.coeff i)]
    simpa only [squareWindow,pow_two] using hq
  have h := difference_square_sum (fun i : Fin (N+1) => p.coeff i.val)
    (fun i : Fin (N+1) => q.coeff i.val) (N+1) hpF hqF
  rw [← Finset.sum_range (fun i => (q.coeff i-p.coeff i)*(q.coeff i-p.coeff i))] at h
  simpa only [squareWindow,coeff_sub,pow_two] using h

theorem squareWindow_eq_support_sum (p : ℤ[X]) (N : ℕ) (hp : p.natDegree≤N) :
    squareWindow p N=∑ i ∈ p.support, p.coeff i^2 := by
  symm
  apply Finset.sum_subset
  · intro i hi
    have hiN : i≤N := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hp
    exact Finset.mem_range.mpr (by omega)
  · intro i _ hi
    have hz : p.coeff i=0 := by
      by_contra h
      exact hi (mem_support_iff.mpr h)
    simp only [hz,zero_pow (by decide : (2:ℕ)≠0)]

#print axioms coeff_mul_reflect_self
#print axioms difference_squareWindow
#print axioms squareWindow_eq_support_sum
end AiMath.Littlewood
