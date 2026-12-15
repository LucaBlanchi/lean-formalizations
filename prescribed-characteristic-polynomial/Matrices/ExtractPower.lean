module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

@[expose] public section


open Polynomial
namespace Matrices

/-- Extract the entire power of an irreducible factor of a nonzero cofactor. -/
theorem extractPower {K : Type*} [Field K] {f g : K[X]}
    (hf : Irreducible f) (hg : g ≠ 0) (hd : f ∣ g) :
    ∃ (a : ℕ) (h : K[X]), 0 < a ∧ g = f ^ a * h ∧ IsCoprime f h ∧ h ≠ 0 := by
  obtain ⟨a, h, hnd, he⟩ := WfDvdMonoid.max_power_factor' hg hf.not_isUnit
  refine ⟨a, h, ?_, he, hf.coprime_iff_not_dvd.mpr hnd, ?_⟩
  · apply Nat.pos_of_ne_zero
    rintro rfl
    simp only [pow_zero, one_mul] at he
    exact hnd (he ▸ hd)
  · rintro rfl
    exact hnd (dvd_zero _)

end Matrices
