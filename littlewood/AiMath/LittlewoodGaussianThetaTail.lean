module

public import AiMath.LittlewoodBinomialExpWeight
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace AiMath.Littlewood
open scoped Classical

noncomputable def gaussianTheta (a : ℝ) : ℝ :=
  ∑' j : ℤ,Real.exp (-a*(j:ℝ)^2)

theorem gaussian_succ_le_geometric {a : ℝ} (ha : 0<a) (n : ℕ) :
    Real.exp (-a*((n:ℝ)+1)^2)≤Real.exp (-a)*(Real.exp (-a))^n := by
  rw [← Real.exp_nat_mul,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hn : (0:ℝ)≤n := by positivity
  nlinarith [mul_nonneg ha.le (sq_nonneg (n:ℝ)),mul_nonneg ha.le hn]

theorem summable_gaussian_succ {a : ℝ} (ha : 0<a) :
    Summable (fun n : ℕ => Real.exp (-a*((n:ℝ)+1)^2)) := by
  have hr0 : 0≤Real.exp (-a) := (Real.exp_pos _).le
  have hr1 : Real.exp (-a)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact ((summable_geometric_of_lt_one hr0 hr1).mul_left (Real.exp (-a))).of_nonneg_of_le
    (fun n => (Real.exp_pos _).le) (gaussian_succ_le_geometric ha)

theorem gaussian_succ_tsum_bound {a : ℝ} (ha : 0<a) :
    (∑' n : ℕ,Real.exp (-a*((n:ℝ)+1)^2))≤Real.exp (-a)/(1-Real.exp (-a)) := by
  have hr0 : 0≤Real.exp (-a) := (Real.exp_pos _).le
  have hr1 : Real.exp (-a)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  calc
    _ ≤ ∑' n : ℕ,Real.exp (-a)*(Real.exp (-a))^n :=
      (summable_gaussian_succ ha).tsum_le_tsum (gaussian_succ_le_geometric ha)
        ((summable_geometric_of_lt_one hr0 hr1).mul_left (Real.exp (-a)))
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hr0 hr1,div_eq_mul_inv]

theorem summable_gaussian_int {a : ℝ} (ha : 0<a) :
    Summable (fun j : ℤ => Real.exp (-a*(j:ℝ)^2)) := by
  have hn : Summable (fun n : ℕ => Real.exp (-a*(n:ℝ)^2)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add,Nat.cast_one] using summable_gaussian_succ ha
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · simpa only [Int.cast_natCast] using hn
  · simpa only [Int.cast_neg,Int.cast_natCast,neg_sq] using hn

theorem gaussianTheta_eq_one_add_tail {a : ℝ} (ha : 0<a) :
    gaussianTheta a=1+2*(∑' n : ℕ,Real.exp (-a*((n:ℝ)+1)^2)) := by
  have he : Function.Even (fun j : ℤ => Real.exp (-a*(j:ℝ)^2)) := by
    intro j
    simp only [Int.cast_neg,neg_sq]
  rw [gaussianTheta,tsum_int_eq_zero_add_two_mul_tsum_pnat he (summable_gaussian_int ha)]
  simp only [Int.cast_zero,zero_pow (by decide : 2≠0),mul_zero,Real.exp_zero]
  simp only [Int.cast_natCast,nsmul_eq_mul]
  rw [tsum_pnat_eq_tsum_succ (f:=fun n : ℕ => Real.exp (-a*(n:ℝ)^2))]
  simp only [Nat.cast_add,Nat.cast_one]
  norm_num

/-- A quantitative tail bound for the dual theta series. -/
theorem gaussianTheta_tail_bound {a : ℝ} (ha : 0<a) :
    0≤gaussianTheta a-1 ∧
      gaussianTheta a-1≤2*Real.exp (-a)/(1-Real.exp (-a)) := by
  rw [gaussianTheta_eq_one_add_tail ha]
  have hnon : 0≤∑' n : ℕ,Real.exp (-a*((n:ℝ)+1)^2) := tsum_nonneg (fun _ => (Real.exp_pos _).le)
  have hb := gaussian_succ_tsum_bound ha
  constructor
  · linarith
  · calc
      _ = 2*(∑' n : ℕ,Real.exp (-a*((n:ℝ)+1)^2)) := by ring
      _ ≤ 2*(Real.exp (-a)/(1-Real.exp (-a))) := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = _ := by ring

#print axioms gaussianTheta_tail_bound
end AiMath.Littlewood
