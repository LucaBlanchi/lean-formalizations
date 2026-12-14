module

public import AiMath.LittlewoodFinite
public import AiMath.LittlewoodUniformInstances
public import OdlyzkoPoonen.Probability.SelectedBitWeights
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

namespace AiMath.Littlewood
open OdlyzkoPoonen
open scoped BigOperators Classical

def wordRealSignSum {m : ℕ} (w : Fin m → Bool) : ℝ :=
  ∑ i,(sign (w i):ℝ)

/-- Exact moment generating function on the full fair-sign product space. -/
theorem wordRealSignSum_mgf (m : ℕ) (u : ℝ) :
    uniformAverage (fun w : Fin m → Bool => Real.exp (u*wordRealSignSum w))=(Real.cosh u)^m := by
  have he (w : Fin m → Bool) : Real.exp (u*wordRealSignSum w)=
      ∏ i,Real.exp (u*(sign (w i):ℝ)) := by
    rw [wordRealSignSum,Finset.mul_sum,Real.exp_sum]
  simp_rw [he]
  calc
    _ = ∏ _i : Fin m,(Real.exp (u*(sign false:ℝ))+Real.exp (u*(sign true:ℝ)))/2 :=
      (uniformAverage_fintype_congr _ _ (fun w : Fin m → Bool => ∏ i,Real.exp (u*(sign (w i):ℝ)))).trans
        (uniformAverage_bool_product (fun (_ : Fin m) b => Real.exp (u*(sign b:ℝ))))
    _ = _ := by simp [sign,Real.cosh_eq,div_pow]

theorem wordRealSignSum_mgf_bound (m : ℕ) (u : ℝ) :
    uniformAverage (fun w : Fin m → Bool => Real.exp (u*wordRealSignSum w))≤
      Real.exp ((m:ℝ)*u^2/2) := by
  rw [wordRealSignSum_mgf]
  calc
    _ ≤ (Real.exp (u^2/2))^m :=
      pow_le_pow_left₀ (Real.cosh_pos u).le (Real.cosh_le_exp_half_sq u) m
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

#print axioms wordRealSignSum_mgf_bound
end AiMath.Littlewood
