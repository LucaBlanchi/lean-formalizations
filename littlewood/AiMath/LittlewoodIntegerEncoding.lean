module

public import AiMath.LittlewoodSparseAlphabet
public import AiMath.LittlewoodWindowNorm

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped BigOperators Classical

/-- The canonical signed-magnitude representation, with a unique zero. -/
def encodeSparseInteger (B : ℕ) (z : ℤ) (hz : z.natAbs ≤ B) : SparseLetter B :=
  if h : z=0 then none else
    some (if z<0 then true else false, ⟨z.natAbs-1, by
      have hp : 0 < z.natAbs := Int.natAbs_pos.mpr h
      omega⟩)

theorem magnitude_encodeSparseInteger (B : ℕ) (z : ℤ) (hz : z.natAbs ≤ B) :
    sparseLetterMagnitude (encodeSparseInteger B z hz) = z.natAbs := by
  by_cases h : z=0
  · simp [encodeSparseInteger,h,sparseLetterMagnitude]
  · simp only [encodeSparseInteger,dite_eq_right h,sparseLetterMagnitude]
    have hp : 0 < z.natAbs := Int.natAbs_pos.mpr h
    omega

theorem activity_encodeSparseInteger (B : ℕ) (z : ℤ) (hz : z.natAbs ≤ B) :
    sparseLetterActivity (encodeSparseInteger B z hz) = if z=0 then 0 else 1 := by
  by_cases h : z=0 <;> simp [encodeSparseInteger,h,sparseLetterActivity]

theorem value_encodeSparseInteger (B : ℕ) (z : ℤ) (hz : z.natAbs ≤ B) :
    sparseLetterValue (encodeSparseInteger B z hz) = z := by
  by_cases h : z=0
  · simp [encodeSparseInteger,h,sparseLetterValue]
  · have hp : 0 < z.natAbs := Int.natAbs_pos.mpr h
    have hm : ((z.natAbs-1:ℕ):ℤ)+1 = (z.natAbs:ℤ) := by omega
    simp only [encodeSparseInteger,dite_eq_right h]
    split_ifs with hn
    · simp only [sparseLetterValue]
      rw [hm,Int.natCast_natAbs,abs_of_neg hn]
      ring
    · simp only [sparseLetterValue]
      rw [hm,Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt hn)]

/-- Integer coefficients satisfy the stronger elementary bound |a|≤a². -/
theorem int_abs_le_square (z : ℤ) : |z| ≤ z^2 := by
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h]
    nlinarith [sq_nonneg (z-1)]
  · rw [abs_of_neg h]
    nlinarith [sq_nonneg (z+1)]

/-- Every coefficient is in the finite alphabet determined by the norm cap. -/
theorem coeff_natAbs_le_norm_cap (D : ℤ[X]) (N : ℕ)
    (hnorm : (∑ i ∈ D.support, D.coeff i^2) ≤ 4*(N+1:ℤ)) (j : ℕ) :
    (D.coeff j).natAbs ≤ 4*(N+1) := by
  have hsq : D.coeff j^2 ≤ ∑ i ∈ D.support, D.coeff i^2 := by
    by_cases hj : D.coeff j=0
    · rw [hj]
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    · exact Finset.single_le_sum (f:=fun i => D.coeff i^2) (fun _ _ => sq_nonneg _)
        (mem_support_iff.mpr hj)
  have hbound := (int_abs_le_square (D.coeff j)).trans (hsq.trans hnorm)
  rw [← Int.natCast_natAbs] at hbound
  exact_mod_cast hbound

/-- Total magnitude over the degree window is controlled by the same norm
cap. This avoids any assumption that the integer coefficients are signs. -/
theorem window_natAbs_sum_le_norm_cap (D : ℤ[X]) (N : ℕ) (hdeg : D.natDegree ≤ N)
    (hnorm : (∑ i ∈ D.support, D.coeff i^2) ≤ 4*(N+1:ℤ)) :
    (∑ i : Fin (N+1), (D.coeff i.val).natAbs) ≤ 4*(N+1) := by
  have hb : (∑ i : Fin (N+1), |D.coeff i.val|) ≤ 4*(N+1:ℤ) := by
    calc
      _ ≤ ∑ i : Fin (N+1), D.coeff i.val^2 :=
        Finset.sum_le_sum (fun i _ => int_abs_le_square (D.coeff i.val))
      _ = ∑ i ∈ D.support, D.coeff i^2 := by
        rw [← Finset.sum_range (fun i => D.coeff i^2)]
        exact squareWindow_eq_support_sum D N hdeg
      _ ≤ _ := hnorm
  simp only [← Int.natCast_natAbs] at hb
  exact_mod_cast hb

#print axioms value_encodeSparseInteger
#print axioms window_natAbs_sum_le_norm_cap
end AiMath.Littlewood
