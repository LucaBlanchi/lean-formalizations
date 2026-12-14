module

public import OdlyzkoPoonen.Probability.SelectedBitWeights
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace AiMath.Littlewood
open OdlyzkoPoonen
open scoped BigOperators Classical

/-- Cauchy--Schwarz for actual finite uniform averages. -/
theorem uniformAverage_cauchy_schwarz {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    (uniformAverage (fun w => f w*g w))^2 ≤
      uniformAverage (fun w => f w^2)*uniformAverage (fun w => g w^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω) f g
  have hd := div_le_div_of_nonneg_right h (sq_nonneg (Fintype.card Ω:ℝ))
  simpa only [uniformAverage,div_pow,div_mul_div_comm,pow_two] using hd

/-- A lower-tail bound for two possibly dependent binomial counts. Only their
individual quarter-weight moments are used. The output is stronger than the
factor-two bound needed in manuscript (2.5). -/
theorem two_block_quarter_tail {Ω : Type*} [Fintype Ω] (X Y : Ω → ℕ) (n₁ n₂ : ℕ)
    (hX : uniformAverage (fun w => (1/4:ℝ)^(X w))=(5/8:ℝ)^n₁)
    (hY : uniformAverage (fun w => (1/4:ℝ)^(Y w))=(5/8:ℝ)^n₂) :
    uniformProbability (fun w => 4*(X w+Y w) ≤ n₁+n₂) ≤ Real.exp (-(n₁+n₂:ℝ)/32) := by
  let E := n₁+n₂
  let P := uniformProbability (fun w => 4*(X w+Y w) ≤ E)
  let C : ℝ := (6/5:ℝ)^E
  let f : Ω → ℝ := fun w => (1/2:ℝ)^(X w)
  let g : Ω → ℝ := fun w => (1/2:ℝ)^(Y w)
  let m := uniformAverage (fun w => f w*g w)
  have hP0 : 0≤P := uniformProbability_nonneg _
  have hC0 : 0≤C := by positivity
  have hm0 : 0≤m := by
    dsimp [m,f,g]
    unfold uniformAverage
    positivity
  have hmarkov : P≤m*C := by
    rw [show P=uniformProbability (fun w => 4*(X w+Y w) ≤ E) from rfl,
      uniformProbability_eq_average_indicator]
    calc
      _ ≤ uniformAverage (fun w => (1/2:ℝ)^(X w+Y w)*C) := by
        apply uniformAverage_mono
        intro w
        split_ifs with h
        · have hp : (2:ℝ)^(X w+Y w) ≤ C := by
            calc
              _ ≤ ((6/5:ℝ)^4)^(X w+Y w) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
              _ = (6/5:ℝ)^(4*(X w+Y w)) := (pow_mul _ _ _).symm
              _ ≤ C := pow_le_pow_right₀ (by norm_num) h
          rw [div_pow,one_pow,one_div,inv_mul_eq_div]
          exact (le_div_iff₀ (by positivity)).mpr (by simpa using hp)
        · positivity
      _ = m*C := by
        rw [uniformAverage_mul_right]
        congr 1
        simp only [m,f,g,pow_add]
  have hsquare (x : ℕ) : ((1/2:ℝ)^x)^2=(1/4:ℝ)^x := by
    rw [pow_right_comm]
    norm_num
  have hm2 : m^2 ≤ (5/8:ℝ)^E := by
    have h := uniformAverage_cauchy_schwarz f g
    simp only [f,g,hsquare,hX,hY,← pow_add] at h
    simpa only [m,f,g,E,pow_add] using h
  have hP2 : P^2 ≤ (9/10:ℝ)^E := by
    calc
      P^2 ≤ (m*C)^2 := pow_le_pow_left₀ hP0 hmarkov 2
      _ = m^2*C^2 := mul_pow _ _ _
      _ ≤ (5/8:ℝ)^E*C^2 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg C)
      _ = _ := by
        dsimp [C]
        rw [pow_right_comm (6/5:ℝ) E 2,← mul_pow]
        norm_num
  have hExp : (9/10:ℝ)^E ≤ Real.exp (-(E:ℝ)/16) := by
    have hb : (9/10:ℝ) ≤ Real.exp (-(1/16:ℝ)) := by
      have h := Real.add_one_le_exp (-(1/16:ℝ))
      linarith
    calc
      _ ≤ (Real.exp (-(1/16:ℝ)))^E := pow_le_pow_left₀ (by norm_num) hb E
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hsq : (Real.exp (-(E:ℝ)/32))^2=Real.exp (-(E:ℝ)/16) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hp := hP2.trans hExp
  rw [← hsq] at hp
  have he := Real.exp_pos (-(E:ℝ)/32)
  have hfinal : P ≤ Real.exp (-(E:ℝ)/32) := by nlinarith
  simpa only [P,E,Nat.cast_add] using hfinal

#print axioms two_block_quarter_tail
end AiMath.Littlewood
