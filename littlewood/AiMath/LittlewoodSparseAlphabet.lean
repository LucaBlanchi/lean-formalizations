module

public import AiMath.LittlewoodWeightedCounting
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

namespace AiMath.Littlewood
open scoped BigOperators Classical

/-- A unique zero symbol, or a signed positive integer of magnitude at most B.
The alphabet does not give zero two different sign representations. -/
abbrev SparseLetter (B : ℕ) := Option (Bool × Fin B)

def sparseLetterMagnitude {B : ℕ} : SparseLetter B → ℕ
  | none => 0
  | some (_,i) => i.val+1

def sparseLetterActivity {B : ℕ} : SparseLetter B → ℕ
  | none => 0
  | some _ => 1

def sparseLetterValue {B : ℕ} : SparseLetter B → ℤ
  | none => 0
  | some (false,i) => (i.val:ℤ)+1
  | some (true,i) => -((i.val:ℤ)+1)

def sparseLetterWeight {B : ℕ} (t y : ℝ) : SparseLetter B → ℝ
  | none => 1
  | some (_,i) => y*t^(i.val+1)

theorem sparseLetterValue_injective (B : ℕ) :
    Function.Injective (sparseLetterValue (B:=B)) := by
  intro a b h
  rcases a with _|⟨sa,ia⟩ <;> rcases b with _|⟨sb,ib⟩
  · rfl
  · cases sb <;> simp only [sparseLetterValue] at h <;> omega
  · cases sa <;> simp only [sparseLetterValue] at h <;> omega
  · cases sa <;> cases sb <;> simp only [sparseLetterValue] at h
    all_goals first
      | exact False.elim (by omega)
      | congr 2; apply Fin.ext; omega

theorem sparseLetterWeight_nonneg {B : ℕ} (t y : ℝ) (ht : 0 ≤ t) (hy : 0 ≤ y)
    (a : SparseLetter B) : 0 ≤ sparseLetterWeight t y a := by
  cases a with
  | none => norm_num [sparseLetterWeight]
  | some a => exact mul_nonneg hy (pow_nonneg ht _)

theorem sparseLetterWeight_factor {B : ℕ} (t y : ℝ) (a : SparseLetter B) :
    sparseLetterWeight t y a = t^(sparseLetterMagnitude a)*y^(sparseLetterActivity a) := by
  cases a <;> simp [sparseLetterWeight,sparseLetterMagnitude,sparseLetterActivity,mul_comm]

theorem sum_sparseLetterWeight (B : ℕ) (t y : ℝ) :
    (∑ a : SparseLetter B, sparseLetterWeight t y a) =
      1+2*y*t*(∑ i ∈ Finset.range B, t^i) := by
  have hsum : (∑ i : Fin B, t^(i.val+1)) = t*(∑ i ∈ Finset.range B, t^i) := by
    rw [← Finset.sum_range (fun i => t^(i+1))]
    simp only [pow_succ]
    rw [← Finset.sum_mul]
    ring
  simp only [SparseLetter,Fintype.sum_option,sparseLetterWeight,Fintype.sum_prod_type,
    Fintype.sum_bool]
  rw [← Finset.mul_sum,hsum]
  ring

theorem sum_sparseLetterWeight_le (B : ℕ) (t y : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (hy : 0 ≤ y) :
    (∑ a : SparseLetter B, sparseLetterWeight t y a) ≤ 1+2*y*t/(1-t) := by
  rw [sum_sparseLetterWeight]
  have hg : (∑ i ∈ Finset.range B, t^i) ≤ (1-t)⁻¹ := by
    simpa only [Nat.Ico_zero_eq_range,pow_zero,one_div] using
      (geom_sum_Ico_le_of_lt_one (m:=0) (n:=B) ht.le ht1)
  have hm := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*y*t by positivity)
  simpa only [div_eq_mul_inv] using add_le_add (le_refl (1:ℝ)) hm

/-- The complete finite-word weight factors into total magnitude and support.
This identity is the generating-function input to the sparse-polynomial count. -/
theorem sparse_word_weight {B m : ℕ} (v : Fin m → SparseLetter B) (t y : ℝ) :
    (∏ i, sparseLetterWeight t y (v i)) =
      t^(∑ i, sparseLetterMagnitude (v i))*y^(∑ i, sparseLetterActivity (v i)) := by
  simp only [sparseLetterWeight_factor,Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum]

#print axioms sparseLetterValue_injective
#print axioms sum_sparseLetterWeight_le
#print axioms sparse_word_weight
end AiMath.Littlewood
