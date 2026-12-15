module

public import Matrices.PolynomialImageHeight
public import Matrices.FactorCoefficientBound

@[expose] public section


namespace Matrices
open Polynomial Module

theorem factor_image_height {n : ℕ} {T : ℝ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hT : 0 ≤ T) (hA : ∀ i j, |(A i j : ℝ)| ≤ T) {f : ℤ[X]}
    (hm : f.Monic) (hf : f ∣ A.charpoly) :
    let P := LinearMap.range ((aeval A f).map (Int.castRingHom ℚ)).toLin'
    rationalHeight P ≤
      (Real.sqrt n * (((f.natDegree:ℝ)+1)*(2*max 1 (n:ℝ))^n*
        (max 1 (n:ℝ))^f.natDegree*T^f.natDegree)) ^ finrank ℚ P := by
  apply polynomial_image_height hT (by positivity) hA le_rfl
  intro k _
  exact factor_coefficient_bound hT hA hm hf k
end Matrices
