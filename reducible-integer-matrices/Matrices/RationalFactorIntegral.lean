module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section


namespace Matrices
open Polynomial

/-- A monic rational divisor of a monic integral polynomial descends to ℤ. -/
theorem rational_factor_integral {p : ℤ[X]} (hp : p.Monic) {f : ℚ[X]} (hm : f.Monic)
    (hf : f ∣ p.map (Int.castRingHom ℚ)) :
    ∃ F : ℤ[X], F.Monic ∧ F ∣ p ∧ F.map (Int.castRingHom ℚ) = f ∧ F.natDegree = f.natDegree := by
  obtain ⟨F, he⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hp (g := f) hf
  rw [hm.leadingCoeff, C_1, mul_one] at he
  change F.map (Int.castRingHom ℚ) = f at he
  have hi : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hF : F.Monic := monic_of_injective hi (he.symm ▸ hm)
  refine ⟨F, hF, ?_, he, ?_⟩
  · rw [← map_dvd_map (Int.castRingHom ℚ) hi hF, he]
    exact hf
  · rw [← he, hF.natDegree_map]

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {f g : ℚ[X]}

theorem rational_charpoly_factor_integral (hm : f.Monic)
    (hf : f ∣ (A.map (Int.castRingHom ℚ)).charpoly) :
    ∃ F : ℤ[X], F.Monic ∧ F ∣ A.charpoly ∧ F.map (Int.castRingHom ℚ) = f ∧
      F.natDegree = f.natDegree := by
  rw [Matrix.charpoly_map] at hf
  exact rational_factor_integral A.charpoly_monic hm hf

theorem rational_charpoly_factors_integral (hf : f.Monic) (hg : g.Monic)
    (he : f * g = (A.map (Int.castRingHom ℚ)).charpoly) :
    ∃ F G : ℤ[X], F.Monic ∧ G.Monic ∧ F.map (Int.castRingHom ℚ) = f ∧
      G.map (Int.castRingHom ℚ) = g ∧ F * G = A.charpoly := by
  obtain ⟨F, hF, _, ef, _⟩ := rational_charpoly_factor_integral (A := A) hf (dvd_of_mul_right_eq _ he)
  obtain ⟨G, hG, _, eg, _⟩ := rational_charpoly_factor_integral (A := A) hg (dvd_of_mul_left_eq _ he)
  refine ⟨F,G,hF,hG,ef,eg,?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [Polynomial.map_mul, ef, eg, he, Matrix.charpoly_map]

end Matrices
