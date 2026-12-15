module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section


open Polynomial
namespace Matrices

variable {K : Type*} [Field K] {f h : K[X]} {m a : ℕ} {t : K}

/-- Expansion along the perturbed diagonal entry, after extracting the common power. -/
theorem powerSplit_identity (f h : K[X]) (t : K) (ha : a ≤ m) :
    f^m - C t * (f^a * h) = f^a * (f^(m-a) - C t * h) := by
  rw [mul_sub, ← pow_add, Nat.add_sub_of_le ha, mul_left_comm (C t)]

/-- Nonzero perturbations of a primary characteristic polynomial yield coprime blocks. -/
theorem powerSplit_coprime (ha : a < m) (ht : t ≠ 0) (hh : IsCoprime f h) :
    IsCoprime (f^a) (f^(m-a) - C t * h) := by
  apply IsCoprime.pow_left
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt ha).ne'
  rw [hj, pow_succ, IsCoprime.mul_sub_right_right_iff,
    isCoprime_mul_unit_left_right (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ht))]
  exact hh

/-- The lower-degree perturbation leaves the degree of the second factor unchanged. -/
theorem powerSplit_natDegree (t : K) (hd : h.natDegree < (m-a) * f.natDegree) :
    (f^(m-a) - C t * h).natDegree = (m-a) * f.natDegree := by
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_pow]
  rw [natDegree_pow]
  exact lt_of_le_of_lt (natDegree_C_mul_le _ _) hd

theorem powerSplit_monic (t : K) (hf : f.Monic) (hd : h.natDegree < (m-a) * f.natDegree) :
    (f^(m-a) - C t * h).Monic := by
  apply (hf.pow _).sub_of_left
  apply degree_lt_degree
  rw [natDegree_pow]
  exact lt_of_le_of_lt (natDegree_C_mul_le _ _) hd

/-- The diagonal cofactor has smaller degree than the characteristic polynomial. -/
theorem powerSplit_small (hf : f ≠ 0) (hh : h ≠ 0)
    (hd : (f^a * h).natDegree < (f^m).natDegree) :
    a < m ∧ h.natDegree < (m-a) * f.natDegree := by
  rw [natDegree_mul (pow_ne_zero _ hf) hh, natDegree_pow, natDegree_pow] at hd
  constructor
  · by_contra! hma
    exact (not_le_of_gt hd) ((Nat.mul_le_mul_right _ hma).trans (Nat.le_add_right _ _))
  · rw [Nat.sub_mul]
    omega

end Matrices
