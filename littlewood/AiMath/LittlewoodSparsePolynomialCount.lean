module

public import AiMath.LittlewoodIntegerEncoding
public import AiMath.LittlewoodSparseWordCount

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped BigOperators Classical

/-- The full family under the degree, norm and support caps. Zero is included;
its presence only enlarges the count used in the probability estimate. -/
abbrev NormSparsePolynomial (N s : ℕ) := {D : ℤ[X] // D.natDegree ≤ N ∧
  (∑ i ∈ D.support, D.coeff i^2) ≤ 4*(N+1:ℤ) ∧ D.support.card ≤ s}

def encodeNormSparsePolynomial (N s : ℕ) (D : NormSparsePolynomial N s) :
    Fin (N+1) → SparseLetter (4*(N+1)) := fun i =>
  encodeSparseInteger _ (D.val.coeff i.val)
    (coeff_natAbs_le_norm_cap D.val N D.property.2.1 i.val)

theorem window_activity_sum_eq_support (D : ℤ[X]) (N : ℕ) (hdeg : D.natDegree ≤ N) :
    (∑ i : Fin (N+1), if D.coeff i.val=0 then (0:ℕ) else 1) = D.support.card := by
  rw [← Finset.sum_range (fun i => if D.coeff i=0 then (0:ℕ) else 1)]
  have heq : (Finset.range (N+1)).filter (fun i => D.coeff i ≠ 0) = D.support := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,mem_support_iff]
    constructor
    · exact fun h => h.2
    · intro hi
      exact ⟨by have := (le_natDegree_of_ne_zero hi).trans hdeg; omega,hi⟩
  rw [← heq]
  simpa only [ne_eq,ite_not,Nat.cast_id] using
    (Finset.sum_boole (R:=ℕ) (fun i => D.coeff i ≠ 0) (Finset.range (N+1)))

theorem encodeNormSparsePolynomial_valid (N s : ℕ) (D : NormSparsePolynomial N s) :
    (∑ i, sparseLetterMagnitude (encodeNormSparsePolynomial N s D i)) ≤ 4*(N+1) ∧
    (∑ i, sparseLetterActivity (encodeNormSparsePolynomial N s D i)) ≤ s := by
  constructor
  · simp only [encodeNormSparsePolynomial,magnitude_encodeSparseInteger]
    exact window_natAbs_sum_le_norm_cap D.val N D.property.1 D.property.2.1
  · simp only [encodeNormSparsePolynomial,activity_encodeSparseInteger]
    rw [window_activity_sum_eq_support D.val N D.property.1]
    exact D.property.2.2

theorem encodeNormSparsePolynomial_injective (N s : ℕ) :
    Function.Injective (encodeNormSparsePolynomial N s) := by
  intro D E h
  apply Subtype.ext
  ext j
  by_cases hj : j<N+1
  · have hv := congrArg (fun v => sparseLetterValue (v ⟨j,hj⟩)) h
    simpa only [encodeNormSparsePolynomial,value_encodeSparseInteger] using hv
  · have hD : D.val.natDegree<j := by have := D.property.1; omega
    have hE : E.val.natDegree<j := by have := E.property.1; omega
    rw [coeff_eq_zero_of_natDegree_lt hD,coeff_eq_zero_of_natDegree_lt hE]

noncomputable instance normSparsePolynomialFintype (N s : ℕ) :
    Fintype (NormSparsePolynomial N s) :=
  Fintype.ofInjective (encodeNormSparsePolynomial N s) (encodeNormSparsePolynomial_injective N s)

/-- A finite generating-function bound for the actual integer polynomials
under the paper's caps, with arbitrary integer coefficients. -/
theorem norm_sparse_polynomial_count (N s : ℕ) (t y : ℝ)
    (ht : 0 < t) (ht1 : t < 1) (hy : 0 < y) (hy1 : y ≤ 1) :
    (Nat.card (NormSparsePolynomial N s):ℝ) * (t^(4*(N+1))*y^s) ≤
      (1+2*y*t/(1-t))^(N+1) := by
  let E := {v : Fin (N+1) → SparseLetter (4*(N+1)) //
    (∑ i, sparseLetterMagnitude (v i)) ≤ 4*(N+1) ∧
    (∑ i, sparseLetterActivity (v i)) ≤ s}
  let f : NormSparsePolynomial N s → E := fun D =>
    ⟨encodeNormSparsePolynomial N s D,encodeNormSparsePolynomial_valid N s D⟩
  have hf : Function.Injective f := by
    intro D E h
    exact encodeNormSparsePolynomial_injective N s (congrArg Subtype.val h)
  have hcard : Nat.card (NormSparsePolynomial N s) ≤ Nat.card E := by
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f hf
  calc
    _ ≤ (Nat.card E:ℝ)*(t^(4*(N+1))*y^s) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ _ := sparse_word_count (4*(N+1)) (N+1) (4*(N+1)) s t y ht ht1 hy hy1

#print axioms norm_sparse_polynomial_count
end AiMath.Littlewood
