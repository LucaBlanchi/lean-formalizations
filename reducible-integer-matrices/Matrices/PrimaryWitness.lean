module

public import Matrices.CyclicVector
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Algebra.GroupWithZero.Divisibility

@[expose] public section


/-! A cyclic basis from a minimal polynomial of full primary degree (§4). -/
namespace Matrices

open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {A : Module.End K V} {f : K[X]} {m : ℕ}

/-- A primary minimal polynomial is already attained on a single vector. -/
theorem exists_primary_witness (hf : Irreducible f) (hm : 1 ≤ m)
    (hmin : minpoly K A = f ^ m) :
    ∃ x : V, (aeval A f ^ m) x = 0 ∧ (aeval A f ^ (m-1)) x ≠ 0 := by
  have hzero := minpoly.aeval K A
  rw [hmin, map_pow] at hzero
  have hnonzero : aeval A (f ^ (m-1)) ≠ 0 := by
    intro h
    have hd := minpoly.dvd K A h
    rw [hmin, pow_dvd_pow_iff hf.ne_zero hf.not_isUnit] at hd
    exact (Nat.not_le.mpr (Nat.sub_lt hm Nat.one_pos)) hd
  rw [map_pow] at hnonzero
  by_contra hn
  apply hnonzero
  ext x
  by_contra h
  exact hn ⟨x, by rw [hzero]; rfl, h⟩

/-- If the minimal polynomial has full degree, one orbit is a basis. -/
theorem exists_primary_orbit_basis [FiniteDimensional K V] (hf : Irreducible f)
    (hm : 1 ≤ m) (hmin : minpoly K A = f ^ m) (hd : m * f.natDegree = Module.finrank K V) :
    ∃ (x : V) (b : Module.Basis (Fin (m * f.natDegree)) K V),
      ∀ i, b i = (A ^ i.val) x := by
  obtain ⟨x, h, hx⟩ := exists_primary_witness hf hm hmin
  exact ⟨x, primaryOrbitBasis hf h hx hd, primaryOrbitBasis_apply hf h hx hd⟩

end Matrices
