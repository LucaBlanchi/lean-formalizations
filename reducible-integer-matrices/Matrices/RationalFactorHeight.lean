module

public import Matrices.RationalFactorIntegral
public import Matrices.FactorImageHeight

@[expose] public section


namespace Matrices
open Polynomial Module

variable {n : ℕ}

theorem aeval_integer_matrix_toLin (A : Matrix (Fin n) (Fin n) ℤ) (F : ℤ[X]) :
    ((aeval A F).map (Int.castRingHom ℚ)).toLin' =
      aeval (A.map (Int.castRingHom ℚ)).toLin' (F.map (Int.castRingHom ℚ)) := by
  let ψ : Matrix (Fin n) (Fin n) ℤ →+* Module.End ℚ (Fin n → ℚ) :=
    Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp (Int.castRingHom ℚ).mapMatrix
  exact map_aeval_eq_aeval_map (φ := Int.castRingHom ℚ) (ψ := ψ) (Subsingleton.elim _ _) F A

/-- Height of the rational image of any monic divisor of the characteristic polynomial. -/
theorem rational_factor_height {T : ℝ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hT : 0 ≤ T) (hA : ∀ i j, |(A i j : ℝ)| ≤ T) {f : ℚ[X]}
    (hm : f.Monic) (hf : f ∣ (A.map (Int.castRingHom ℚ)).charpoly) :
    let P := LinearMap.range (aeval (A.map (Int.castRingHom ℚ)).toLin' f)
    rationalHeight P ≤
      (Real.sqrt n * (((f.natDegree : ℝ) + 1) * (2 * max 1 (n : ℝ)) ^ n *
        (max 1 (n : ℝ)) ^ f.natDegree * T ^ f.natDegree)) ^ finrank ℚ P := by
  obtain ⟨F,hF,hdiv,he,hd⟩ := rational_charpoly_factor_integral hm hf
  have h := factor_image_height hT hA hF hdiv
  dsimp only at h
  rw [aeval_integer_matrix_toLin, he, hd] at h
  exact h

end Matrices
