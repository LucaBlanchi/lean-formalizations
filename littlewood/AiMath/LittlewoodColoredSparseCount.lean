module

public import AiMath.LittlewoodWeightedCounting

@[expose] public section

namespace AiMath.Littlewood
open scoped BigOperators Classical

def optionActivity {α : Type*} : Option α → ℕ
  | none => 0
  | some _ => 1

def optionWeight {α : Type*} (y : ℝ) : Option α → ℝ
  | none => 1
  | some _ => y

theorem optionWeight_pow {α : Type*} (y : ℝ) (x : Option α) :
    optionWeight y x=y^optionActivity x := by cases x <;> simp [optionWeight,optionActivity]

/-- A generating-function estimate for arbitrary finite colors on a sparse
set of positions. Absent and present-with-zero-color are distinct symbols. -/
theorem colored_sparse_word_count {ι α : Type*} [Fintype ι] [Fintype α]
    (s : ℕ) (y : ℝ) (hy : 0<y) (hy1 : y≤1) :
    (Nat.card {v : ι → Option α // (∑ i, optionActivity (v i))≤s} : ℝ)*y^s ≤
      (1+(Fintype.card α:ℝ)*y)^Fintype.card ι := by
  have hw (x : Option α) : 0≤optionWeight y x := by
    cases x <;> simp [optionWeight,hy.le]
  have he (v : ι → Option α) (hv : (∑ i, optionActivity (v i))≤s) :
      y^s ≤ ∏ i, optionWeight y (v i) := by
    simp only [optionWeight_pow,Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one hy.le hy1 hv
  have h := weighted_word_count (fun v : ι → Option α => (∑ i, optionActivity (v i))≤s)
    (optionWeight y) hw (y^s) he
  simpa only [Fintype.sum_option,optionWeight,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] using h

#print axioms colored_sparse_word_count
end AiMath.Littlewood
