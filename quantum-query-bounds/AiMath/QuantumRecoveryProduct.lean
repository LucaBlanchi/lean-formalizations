module

public import AiMath.QuantumRecoveryColors
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace AiMath.Quantum

noncomputable def recoveryThreshold (r : ℕ) (h : ℝ) : ℕ := ⌊2*h^2/(r:ℝ)⌋₊

 theorem recovery_min_product {a b : ℕ} :
    min a b*(a+b)≤2*(a*b) := by
  by_cases hab:a≤b
  · rw [min_eq_left hab]
    nlinarith
  · rw [min_eq_right (by omega : b≤a)]
    nlinarith

/-- The product promise gives a bound for the unknown minority; no majority
or nonempty-marked-set promise is assumed. -/
theorem recovery_minority_le_threshold {r a b : ℕ} {h : ℝ}
    (hr : 0<r) (hab : a+b=r) (hp : (a:ℝ)*(b:ℝ)≤h^2) :
    min a b≤recoveryThreshold r h := by
  have hrR : (0:ℝ)<r := by exact_mod_cast hr
  have hm : ((min a b:ℕ):ℝ)*(r:ℝ)≤2*((a:ℝ)*(b:ℝ)) := by
    exact_mod_cast (hab ▸ recovery_min_product (a:=a) (b:=b))
  apply (Nat.le_floor_iff (by positivity : 0≤2*h^2/(r:ℝ))).mpr
  exact (le_div_iff₀ hrR).mpr (hm.trans (by nlinarith))

 theorem recovery_readall_cost {r : ℕ} {h : ℝ} (hr : 0<r) (hh : 0≤h)
    (hk : r≤2*recoveryThreshold r h) : (r:ℝ)≤2*h := by
  have hrR : (0:ℝ)<r := by exact_mod_cast hr
  have hf : (recoveryThreshold r h:ℝ)≤2*h^2/(r:ℝ) :=
    Nat.floor_le (by positivity)
  have hf' := (le_div_iff₀ hrR).mp hf
  have hkR : (r:ℝ)≤2*(recoveryThreshold r h:ℝ) := by exact_mod_cast hk
  have hm := mul_nonneg hrR.le (sub_nonneg.mpr hkR)
  nlinarith

 theorem recovery_nontrivial_threshold_cost {r : ℕ} {h : ℝ} (hr : 0<r) (hh : 0≤h)
    (hk : 2*recoveryThreshold r h<r) :
    (recoveryThreshold r h:ℝ)≤h ∧
      Real.sqrt ((r:ℝ)*(recoveryThreshold r h:ℝ))≤Real.sqrt 2*h := by
  have hrR : (0:ℝ)<r := by exact_mod_cast hr
  have hf : (recoveryThreshold r h:ℝ)≤2*h^2/(r:ℝ) :=
    Nat.floor_le (by positivity)
  have hf' := (le_div_iff₀ hrR).mp hf
  have hkR : 2*(recoveryThreshold r h:ℝ)<(r:ℝ) := by exact_mod_cast hk
  have hK0 : (0:ℝ)≤recoveryThreshold r h := Nat.cast_nonneg _
  constructor
  · have hm := mul_nonneg hK0 (sub_nonneg.mpr hkR.le)
    nlinarith
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · exact mul_nonneg (Real.sqrt_nonneg (2:ℝ)) hh
    · rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
      nlinarith [hf']

#print axioms recovery_minority_le_threshold
#print axioms recovery_readall_cost
#print axioms recovery_nontrivial_threshold_cost
end AiMath.Quantum
