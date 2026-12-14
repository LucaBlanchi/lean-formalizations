module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

theorem arcsin_lipschitz_inner {u v : ℝ} (hu : u∈Set.Icc (0:ℝ) (3/4))
    (hv : v∈Set.Icc (0:ℝ) (3/4)) :
    |Real.arcsin u-Real.arcsin v| ≤ 2*|u-v| := by
  have hd : ∀ x∈Set.Icc (0:ℝ) (3/4), DifferentiableAt ℝ Real.arcsin x := by
    intro x hx
    exact (Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt
  have hb : ∀ x∈Set.Icc (0:ℝ) (3/4), ‖deriv Real.arcsin x‖≤2 := by
    intro x hx
    have hh := mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤(3/4:ℝ)+x by linarith [hx.1])
    have hp : 0<1-x^2 := by nlinarith
    have hs := Real.sqrt_pos.2 hp
    have hsquare := Real.sq_sqrt hp.le
    have hhalf : (1/2:ℝ)≤Real.sqrt (1-x^2) := by nlinarith
    rw [Real.deriv_arcsin,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num) hs)]
    apply (div_le_iff₀ hs).2
    linarith
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hd hb (convex_Icc (0:ℝ) (3/4)) hu hv
  simpa only [Real.norm_eq_abs,abs_sub_comm] using h

#print axioms arcsin_lipschitz_inner
end
end AiMath.Quantum.Hamming
