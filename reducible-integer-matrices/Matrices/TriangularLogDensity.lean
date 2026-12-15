module

public import Matrices.TriangularScale
public import Matrices.DensityIdentity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section


/-! Logarithmic diagonal and unitriangular coordinates for the QR density. -/
namespace Matrices
open MeasureTheory Matrix Finset
open scoped ENNReal

theorem lintegral_pi_exp {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℝ≥0∞) :
    (∫⁻ a in {a : ι → ℝ | ∀ i, 0 < a i}, F a) =
      ∫⁻ t : ι → ℝ, ENNReal.ofReal (∏ i, Real.exp (t i)) * F (Real.exp ∘ t) := by
  classical
  let f := fun t : ι → ℝ => Real.exp ∘ t
  let D := fun t : ι → ℝ => ContinuousLinearMap.pi fun i =>
    Real.exp (t i) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)
  have hd (t) : HasFDerivAt f (D t) t := by
    exact hasFDerivAt_pi.mpr (fun i => (hasFDerivAt_apply i t).exp)
  have det (t) : (D t).det = ∏ i, Real.exp (t i) := by
    have dh : (D t).toLinearMap = Matrix.toLin' (diagonal (f t)) := by
      rw [Matrix.diagonal_toLin']
      rfl
    change LinearMap.det (D t).toLinearMap = _
    rw [dh, LinearMap.det_toLin', Matrix.det_diagonal]
    rfl
  have hi : Function.Injective f := fun _ _ h => funext fun i =>
    Real.exp_injective (congrFun h i)
  have hr : Set.range f = {a : ι → ℝ | ∀ i, 0 < a i} := by
    ext a
    constructor
    · rintro ⟨t,rfl⟩ i
      exact Real.exp_pos _
    · intro ha
      exact ⟨Real.log ∘ a, funext fun i => Real.exp_log (ha i)⟩
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (f := f) (f' := D) MeasurableSet.univ (fun t _ => (hd t).hasFDerivWithinAt) hi.injOn F
  rw [Set.image_univ, hr, Measure.restrict_univ] at h
  refine h.trans (lintegral_congr fun t => ?_)
  rw [det, abs_of_pos (prod_pos (fun i _ => Real.exp_pos (t i)))]

theorem triangular_log_density {n : ℕ} (F : (Fin n → ℝ) → (UpperPair n → ℝ) → ℝ≥0∞) :
    (∫⁻ a in {a : Fin n → ℝ | ∀ i, 0 < a i},
      ENNReal.ofReal (∏ i, a i ^ (n - 1 - i.val)) * ∫⁻ c, F a c) =
    ∫⁻ t : Fin n → ℝ,
      ENNReal.ofReal ((∏ i, Real.exp (t i)) ^ n *
        ∏ i, ∏ j with i < j, Real.exp (t i) / Real.exp (t j)) *
      ∫⁻ u : UpperPair n → ℝ, F (Real.exp ∘ t) (fun p => Real.exp (t p.val.1) * u p) := by
  rw [lintegral_pi_exp]
  apply lintegral_congr
  intro t
  let a := Real.exp ∘ t
  have ha (i) : 0 < a i := Real.exp_pos _
  have hp := prod_pos (s := univ) (fun i _ => pow_pos (ha i) (n - 1 - i.val))
  have hq := prod_pos (s := univ) (fun i _ => ha i)
  rw [triangular_scale ha (F a), ← mul_assoc (ENNReal.ofReal (∏ i, a i ^ (n - 1 - i.val))),
    ← ENNReal.ofReal_mul hp.le, ← mul_assoc]
  rw [show (∏ i, Real.exp (t i)) = ∏ i, a i from rfl, ← ENNReal.ofReal_mul hq.le,
    mul_comm (∏ i, a i), ← sq, triangular_density_identity a (fun i => (ha i).ne')]

  rfl
end Matrices
