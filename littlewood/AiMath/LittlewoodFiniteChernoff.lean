module

public import OdlyzkoPoonen.Probability.FiniteBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood
open OdlyzkoPoonen
open scoped Classical

/-- Chernoff's argument with a proved MGF bound on a finite sample space. -/
theorem finite_gaussian_chernoff {α : Type*} [Fintype α] (X : α → ℝ)
    {v : ℝ} (hv : 0<v)
    (hmgf : ∀ u : ℝ,uniformAverage (fun a => Real.exp (u*X a))≤Real.exp (v*u^2/2))
    {t : ℝ} (ht : 0≤t) :
    uniformProbability (fun a => t≤X a)≤Real.exp (-t^2/(2*v)) := by
  let u := t/v
  have hu : 0≤u := div_nonneg ht hv.le
  rw [uniformProbability_eq_average_indicator]
  calc
    _ ≤ uniformAverage (fun a => Real.exp (u*X a)*Real.exp (-u*t)) := by
      apply uniformAverage_mono
      intro a
      split_ifs with h
      · rw [← Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        nlinarith [mul_le_mul_of_nonneg_left h hu]
      · positivity
    _ = uniformAverage (fun a => Real.exp (u*X a))*Real.exp (-u*t) :=
      uniformAverage_mul_right _ _
    _ ≤ Real.exp (v*u^2/2)*Real.exp (-u*t) :=
      mul_le_mul_of_nonneg_right (hmgf u) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [u]; field_simp <;> ring

#print axioms finite_gaussian_chernoff
end AiMath.Littlewood
