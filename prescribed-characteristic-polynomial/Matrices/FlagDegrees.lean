module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

@[expose] public section


namespace Matrices

/-- Number of entries strictly above the diagonal blocks. -/
def crossDegree {r : ℕ} (k : Fin r → ℕ) : ℕ :=
  ∑ i, ∑ j, if i < j then k i * k j else 0

/-- The diagonal blocks and the two triangular parts partition all entries. -/
theorem sum_sq_add_two_crossDegree {r : ℕ} (k : Fin r → ℕ) :
    (∑ i, (k i)^2) + 2 * crossDegree k = (∑ i, k i)^2 := by
  have split (i j : Fin r) : k i * k j =
      (if i = j then k i ^ 2 else 0) +
      ((if i < j then k i * k j else 0) + (if j < i then k j * k i else 0)) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij.ne, hij, not_lt.mpr hij.le]
    · subst j; simp [sq]
    · simp [hij.ne', hij, not_lt.mpr hij.le, mul_comm]
  have rev : (∑ i, ∑ j, if j < i then k j * k i else 0) = crossDegree k := by
    rw [Finset.sum_comm]; rfl
  calc
    _ = ∑ i, ∑ j, ((if i = j then k i ^ 2 else 0) +
          ((if i < j then k i * k j else 0) + (if j < i then k j * k i else 0))) := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        rev, two_mul]
      rfl
    _ = _ := by
      rw [sq, Fintype.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (split i j).symm

/-- The expected exponent equals the dimension of the preserving space. -/
theorem sum_sq_add_crossDegree {r : ℕ} (k : Fin r → ℕ) :
    (∑ i, (k i)^2) + crossDegree k = (∑ i, k i)^2 - crossDegree k := by
  rw [← sum_sq_add_two_crossDegree]
  omega

@[simp] theorem crossDegree_two (k l : ℕ) : crossDegree ![k,l] = k*l := by
  simp [crossDegree, Fin.sum_univ_two]

end Matrices
