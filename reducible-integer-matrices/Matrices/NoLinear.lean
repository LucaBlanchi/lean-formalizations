module

public import Matrices.Region
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section


namespace Matrices

open Polynomial

variable {n : ℕ} {b : Body} {T : ℝ} {A : Mat n}

/-- Lift all entries simultaneously, retaining the underlying integral matrix. -/
theorem InRegion.integer_lift (hA : InRegion b T A) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, B.map (algebraMap ℤ ℚ) = A := by
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => (hA.1 i j).choose
  refine ⟨B, ?_⟩
  ext i j
  rw [Matrix.map_apply]
  change ((B i j : ℤ) : ℚ) = A i j
  exact (hA.1 i j).choose_spec.1.symm

/-- Rational eigenvalues of matrices in either region are integers. -/
theorem InRegion.integer_of_charpoly_root (hA : InRegion b T A) {x : ℚ}
    (hx : A.charpoly.IsRoot x) : ∃ z : ℤ, x = (z : ℚ) := by
  obtain ⟨B, hB⟩ := hA.integer_lift
  have hint : IsIntegral ℤ x := by
    refine ⟨B.charpoly, B.charpoly_monic, ?_⟩
    rw [← eval_map, ← Matrix.charpoly_map, hB]
    exact hx
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨z, by simpa using hz.symm⟩

/-- The factor condition is over ℚ and the root condition is over ℤ. -/
theorem InRegion.integer_root_iff_linear_dvd (hA : InRegion b T A) :
    (∃ z : ℤ, A.charpoly.IsRoot (z : ℚ)) ↔
      ∃ f : ℚ[X], f ∣ A.charpoly ∧ f.natDegree = 1 := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨X - C (z : ℚ), dvd_iff_isRoot.mpr hz, natDegree_X_sub_C _⟩
  · rintro ⟨f, hd, hf⟩
    have hne : f ≠ 0 := by
      intro h
      simp [h] at hf
    have hdeg : f.degree = 1 := by
      simpa using (degree_eq_iff_natDegree_eq hne).mpr hf
    obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one hdeg
    have hroot := hx.dvd hd
    obtain ⟨z, rfl⟩ := hA.integer_of_charpoly_root hroot
    exact ⟨z, hroot⟩

theorem InRegion.no_linear_dvd (hA : InRegion b T A)
    (hno : ¬ ∃ z : ℤ, A.charpoly.IsRoot (z : ℚ)) {f : ℚ[X]}
    (hd : f ∣ A.charpoly) : f.natDegree ≠ 1 :=
  fun hf => hno (hA.integer_root_iff_linear_dvd.mpr ⟨f, hd, hf⟩)

/-- This applies also to the two possibly reducible factors of a coprime split. -/
theorem InRegion.two_le_natDegree_of_dvd (hA : InRegion b T A)
    (hno : ¬ ∃ z : ℤ, A.charpoly.IsRoot (z : ℚ)) {f : ℚ[X]}
    (hu : ¬ IsUnit f) (hd : f ∣ A.charpoly) : 2 ≤ f.natDegree := by
  have hp := natDegree_pos_of_not_isUnit_of_dvd_monic A.charpoly_monic hu hd
  have hn := hA.no_linear_dvd hno hd
  omega

end Matrices
