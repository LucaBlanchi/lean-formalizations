module

public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Matrices.FlagLatticeHeight
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section


/-! Scaling a triangular row by its diagonal entry. -/
namespace Matrices
open MeasureTheory Matrix Finset
open scoped ENNReal

theorem lintegral_scale_coordinates {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (F : (ι → ℝ) → ℝ≥0∞) :
    (∫⁻ v, F v) = ENNReal.ofReal (∏ i, a i) * ∫⁻ u : ι → ℝ, F (fun i => a i * u i) := by
  classical
  let f := (Matrix.toLin' (diagonal a)).toContinuousLinearMap
  have hd : LinearMap.det f.toLinearMap = ∏ i, a i := by
    change LinearMap.det (Matrix.toLin' (diagonal a)) = _
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
  have hp := prod_pos (s := univ) (fun i _ => ha i)
  have he : Function.Bijective f :=
    (f.toLinearMap.equivOfDetNeZero (by rw [hd]; exact hp.ne')).bijective
  have hh := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (f := f) (f' := fun _ => f) MeasurableSet.univ
    (fun x _ => f.hasFDerivAt.hasFDerivWithinAt) he.1.injOn F
  have hf (u) : f u = fun i => a i * u i := by
    change Matrix.toLin' (diagonal a) u = _
    rw [Matrix.diagonal_toLin']
    rfl
  have hd' : f.det = ∏ i, a i := hd
  rw [Set.image_univ, he.2.range_eq, Measure.restrict_univ] at hh
  simp only [hd', abs_of_pos hp, hf] at hh
  exact hh.trans (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

theorem triangular_scale {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (F : (UpperPair n → ℝ) → ℝ≥0∞) :
    (∫⁻ v, F v) = ENNReal.ofReal (∏ i, a i ^ (n - 1 - i.val)) *
      ∫⁻ u : UpperPair n → ℝ, F (fun p => a p.val.1 * u p) := by
  have he : (∏ p : UpperPair n, a p.val.1) = ∏ i, a i ^ (n - 1 - i.val) := by
    rw [upperPair_product (fun i _ => a i)]
    apply prod_congr rfl
    intro i _
    rw [show univ.filter (fun j => i < j) = Ioi i by ext; simp, prod_const, Fin.card_Ioi]
  rw [← he]
  exact lintegral_scale_coordinates (a := fun p : UpperPair n => a p.val.1) (fun p => ha _) F

end Matrices
