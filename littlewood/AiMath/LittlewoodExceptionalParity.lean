module

public import AiMath.LittlewoodFixedParity

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

lemma binaryPolynomial_natDegree_le {d : ℕ} (a : Fin d → Bool) :
    (binaryPolynomial a).natDegree≤d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [binaryPolynomial, ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_lt hi),
    coeff_X_pow, ne_of_gt hi]

lemma reflect_allOnes (n : ℕ) : reflect n (allOnes n)=allOnes n := by
  ext i
  rw [coeff_reflect]
  by_cases hi : i≤n
  · rw [revAt_le hi, allOnes_coeff n (n-i) (by omega), allOnes_coeff n i hi]
  · rw [revAt_eq_self_of_lt (by omega)]

/-- The two P ends are automatically odd. Only the two cross products
can force an index to be exceptional. -/
theorem fixedOdd_of_cross {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool)
    (hab : binaryPolynomial a * binaryPolynomial b=allOnes (d+e))
    (i : ℕ) (hi : i≤d+e)
    (hql : fixedProductCoeff a b i false true=1)
    (hqh : fixedProductCoeff a b i true false=1) : FixedOdd a b i := by
  refine ⟨?_,?_,hql,hqh⟩
  · change (binaryPolynomial a * binaryPolynomial b).coeff i=1
    rw [hab]
    exact allOnes_coeff (d+e) i hi
  · change (reflect d (binaryPolynomial a) * reflect e (binaryPolynomial b)).coeff i=1
    rw [← reflect_mul _ _ (binaryPolynomial_natDegree_le a) (binaryPolynomial_natDegree_le b),
      hab, reflect_allOnes]
    exact allOnes_coeff (d+e) i hi

noncomputable def crossExceptions {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool)
    (I : Finset ℕ) : Finset ℕ :=
  I.filter (fun i => fixedProductCoeff a b i false true≠1 ∨ fixedProductCoeff a b i true false≠1)

theorem fixedOdd_outside_crossExceptions {d e : ℕ}
    (a : Fin d → Bool) (b : Fin e → Bool)
    (hab : binaryPolynomial a * binaryPolynomial b=allOnes (d+e))
    (I : Finset ℕ) (i : ℕ) (hi : i∈I) (hir : i≤d+e)
    (hT : i ∉ crossExceptions a b I) : FixedOdd a b i := by
  have hgood : ¬ (fixedProductCoeff a b i false true≠1 ∨
      fixedProductCoeff a b i true false≠1) := by
    intro hbad
    exact hT (Finset.mem_filter.mpr ⟨hi,hbad⟩)
  exact fixedOdd_of_cross a b hab i hir
    (not_not.mp (not_or.mp hgood).1) (not_not.mp (not_or.mp hgood).2)

#print axioms fixedOdd_of_cross
#print axioms fixedOdd_outside_crossExceptions
end AiMath.Littlewood
