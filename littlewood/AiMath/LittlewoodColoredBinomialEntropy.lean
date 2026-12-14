module

public import AiMath.LittlewoodColoredSparseCount
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

namespace AiMath.Littlewood
open scoped Classical BigOperators

/-- The actual binomial sum in (2.6): choose the exceptional positions,
then choose one of B colors at each chosen position. -/
noncomputable def coloredBinomialPartialSum (N s B : ℕ) : ℝ :=
  ∑ k∈Finset.range (s+1),(N.choose k:ℝ)*(B:ℝ)^k

/-- Retaining the generating-function logarithm, rather than bounding it
by its linear approximation, is essential for the sharp entropy coefficient. -/
theorem coloredBinomialPartialSum_weighted (N s B : ℕ) (hs : s≤N)
    (y : ℝ) (hy : 0<y) (hy1 : y≤1) :
    coloredBinomialPartialSum N s B*y^s≤(1+(B:ℝ)*y)^N := by
  calc
    _=∑ k∈Finset.range (s+1),(N.choose k:ℝ)*(B:ℝ)^k*y^s := by
      rw [coloredBinomialPartialSum,Finset.sum_mul]
    _≤∑ k∈Finset.range (s+1),(N.choose k:ℝ)*((B:ℝ)*y)^k := by
      apply Finset.sum_le_sum
      intro k hk
      have hks : k≤s := by have := Finset.mem_range.mp hk; omega
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy.le hy1 hks) (by positivity)
    _≤∑ k∈Finset.range (N+1),(N.choose k:ℝ)*((B:ℝ)*y)^k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (by intro k _ _; positivity)
    _=_ := by
      rw [show 1+(B:ℝ)*y=(B:ℝ)*y+1 from add_comm _ _,add_pow]
      apply Finset.sum_congr rfl
      intro k _
      simp only [one_pow,mul_one]
      ring

theorem coloredBinomialPartialSum_exp_bound (N s B : ℕ) (hs : s≤N)
    (y : ℝ) (hy : 0<y) (hy1 : y≤1) :
    coloredBinomialPartialSum N s B≤
      Real.exp ((N:ℝ)*Real.log (1+(B:ℝ)*y)-(s:ℝ)*Real.log y) := by
  have h := coloredBinomialPartialSum_weighted N s B hs y hy hy1
  have hA : 0<1+(B:ℝ)*y := by positivity
  calc
    _≤(1+(B:ℝ)*y)^N/y^s := (le_div_iff₀ (pow_pos hy s)).mpr h
    _=_ := by rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hA,Real.exp_log hy]

/-- A pointwise form stronger than (2.6): the error in the exponent is
bounded by the constant log(1/(1-eta)), uniformly in n. -/
theorem single_prescription_entropy_bound {η : ℝ} (hη : 0<η) (hhalf : η<1/2) (n : ℕ) :
    coloredBinomialPartialSum (n+1) (Nat.floor (η*(n:ℝ))) 8≤
      (1/(1-η))*Real.exp ((n:ℝ)*(Real.binEntropy η+η*Real.log 8)) := by
  let y := η/(8*(1-η))
  have hη1 : η<1 := by linarith
  have hcomp : 0<1-η := by linarith
  have hy : 0<y := by dsimp [y]; positivity
  have hy1 : y≤1 := by dsimp [y]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hK : 0<1/(1-η) := by positivity
  have hA : 1+8*y=1/(1-η) := by dsimp [y]; field_simp <;> ring
  have hlogA : Real.log (1+8*y)=-Real.log (1-η) := by rw [hA,one_div,Real.log_inv]
  have hlogy : Real.log y=Real.log η-Real.log 8-Real.log (1-η) := by
    dsimp [y]
    rw [Real.log_div hη.ne' (mul_ne_zero (by norm_num) hcomp.ne'),
      Real.log_mul (by norm_num : (8:ℝ)≠0) hcomp.ne']
    ring
  have hrate : Real.log (1+8*y)-η*Real.log y=Real.binEntropy η+η*Real.log 8 := by
    rw [hlogA,hlogy]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    ring
  have hs : (Nat.floor (η*(n:ℝ)):ℝ)≤η*(n:ℝ) := Nat.floor_le (by positivity)
  have hηn : η*(n:ℝ)≤(n:ℝ) := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hsn : Nat.floor (η*(n:ℝ))≤n+1 := by
    have hsn' : Nat.floor (η*(n:ℝ))≤n := by exact_mod_cast hs.trans hηn
    omega
  have hlogy0 : Real.log y≤0 := Real.log_nonpos hy.le hy1
  calc
    _≤Real.exp (((n+1:ℕ):ℝ)*Real.log (1+(8:ℝ)*y)-
      (Nat.floor (η*(n:ℝ)):ℝ)*Real.log y) :=
        coloredBinomialPartialSum_exp_bound (n+1) _ 8 hsn y hy hy1
    _≤Real.exp (Real.log (1+8*y)+(n:ℝ)*(Real.log (1+8*y)-η*Real.log y)) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonpos_right hs hlogy0
      push_cast
      nlinarith
    _=_ := by rw [hrate,Real.exp_add,Real.exp_log (by positivity),hA]

#print axioms single_prescription_entropy_bound
end AiMath.Littlewood
