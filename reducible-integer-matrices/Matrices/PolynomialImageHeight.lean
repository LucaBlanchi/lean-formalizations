module

public import Matrices.ImageHeight
public import Matrices.PolynomialMatrixBound

@[expose] public section


namespace Matrices
open Polynomial Submodule Module

theorem polynomial_image_height {n d : ℕ} {T C : ℝ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hA : ∀ i j, |(A i j : ℝ)| ≤ T)
    {f : ℤ[X]} (hd : f.natDegree ≤ d)
    (hf : ∀ k ≤ d, |(f.coeff k : ℝ)| ≤ C * T^(d-k)) :
    let P := LinearMap.range ((aeval A f).map (Int.castRingHom ℚ)).toLin'
    rationalHeight P ≤
      (Real.sqrt n * (((d:ℝ)+1)*C*(max 1 (n:ℝ))^d*T^d)) ^ finrank ℚ P := by
  exact image_height_le (aeval A f) (by positivity)
    (polynomial_matrix_entry_bound hT hA hd hf)
end Matrices
