module

public import AiMath.LittlewoodSparseAlphabet

@[expose] public section

namespace AiMath.Littlewood
open scoped BigOperators Classical

/-- Finite generating-function bound for signed integer words with bounded
support and bounded total absolute value. The upper bound is independent of
the size B of the coefficient alphabet. -/
theorem sparse_word_count (B m M s : ℕ) (t y : ℝ)
    (ht : 0 < t) (ht1 : t < 1) (hy : 0 < y) (hy1 : y ≤ 1) :
    (Nat.card {v : Fin m → SparseLetter B //
      (∑ i, sparseLetterMagnitude (v i)) ≤ M ∧
      (∑ i, sparseLetterActivity (v i)) ≤ s} : ℝ) * (t^M*y^s) ≤
      (1+2*y*t/(1-t))^m := by
  let P := fun v : Fin m → SparseLetter B =>
    (∑ i, sparseLetterMagnitude (v i)) ≤ M ∧
    (∑ i, sparseLetterActivity (v i)) ≤ s
  have hw := weighted_word_count P (sparseLetterWeight t y)
    (sparseLetterWeight_nonneg t y ht.le hy.le) (t^M*y^s) (by
      intro v hv
      rw [sparse_word_weight]
      exact mul_le_mul (pow_le_pow_of_le_one ht.le ht1.le hv.1)
        (pow_le_pow_of_le_one hy.le hy1 hv.2) (pow_nonneg hy.le _) (pow_nonneg ht.le _))
  calc
    _ ≤ (∑ a : SparseLetter B, sparseLetterWeight t y a)^m := by
      simpa only [Fintype.card_fin] using hw
    _ ≤ _ := pow_le_pow_left₀
      (Finset.sum_nonneg (fun a _ => sparseLetterWeight_nonneg t y ht.le hy.le a))
      (sum_sparseLetterWeight_le B t y ht ht1 hy.le) m

#print axioms sparse_word_count
end AiMath.Littlewood
