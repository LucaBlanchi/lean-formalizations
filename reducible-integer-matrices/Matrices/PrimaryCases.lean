module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section


/-! The dichotomy by minimal polynomial in §4. -/
namespace Matrices

open Polynomial

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι K} {f : K[X]} {m : ℕ}

/-- The minimal polynomial of a primary matrix is a power of its unique
irreducible factor, including the zero-dimensional case. -/
theorem minpoly_primary_power (hmon : f.Monic) (hf : Irreducible f)
    (hchar : A.charpoly = f ^ m) :
    ∃ s ≤ m, minpoly K A = f ^ s := by
  have hd := A.minpoly_dvd_charpoly
  rw [hchar] at hd
  obtain ⟨s, hs, ha⟩ := (dvd_prime_pow hf.prime m).mp hd
  exact ⟨s, hs, eq_of_monic_of_associated (minpoly.monic A.isIntegral) (hmon.pow s) ha⟩

theorem primary_cases (hmon : f.Monic) (hf : Irreducible f)
    (hchar : A.charpoly = f ^ m) :
    minpoly K A = f ^ m ∨ ∃ s < m, aeval A (f ^ s) = 0 := by
  obtain ⟨s, hs, hmin⟩ := minpoly_primary_power hmon hf hchar
  rcases hs.eq_or_lt with rfl | hlt
  · exact Or.inl hmin
  · exact Or.inr ⟨s, hlt, by rw [← hmin, minpoly.aeval]⟩

end Matrices
