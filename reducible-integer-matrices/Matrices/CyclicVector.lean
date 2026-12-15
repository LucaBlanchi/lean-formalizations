module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.LinearAlgebra.Eigenspace.Zero

@[expose] public section


/-! Exact annihilators of vectors in a primary module (§4). -/
namespace Matrices

open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {A : Module.End K V} {f : K[X]} {x : V} {m : ℕ}

/-- A nonzero vector killed by a power of an irreducible polynomial cannot
be killed by any polynomial coprime to it. -/
theorem dvd_of_primary_annihilation (hf : Irreducible f)
    (hx : x ≠ 0) (h : (aeval A f ^ m) x = 0)
    {p : K[X]} (hp : aeval A p x = 0) : f ∣ p := by
  by_contra hn
  have hc : IsCoprime (f ^ m) p := (hf.coprime_iff_not_dvd.mpr hn).pow_left
  obtain ⟨u, v, huv⟩ := hc
  have he := congrArg (fun q : K[X] => aeval A q x) huv
  simp only [map_add, map_mul, map_pow, map_one, LinearMap.add_apply, Module.End.mul_apply,
    h, hp, map_zero, add_zero, Module.End.one_apply] at he
  exact hx he.symm

/-- The full annihilator of a vector of exact primary order. Neither
finite dimensionality nor a monic normalization is needed. -/
theorem primary_annihilator_iff (hf : Irreducible f)
    (h : (aeval A f ^ m) x = 0) (hx : (aeval A f ^ (m-1)) x ≠ 0)
    (p : K[X]) : aeval A p x = 0 ↔ f ^ m ∣ p := by
  constructor
  · intro hp
    induction m generalizing p x with
    | zero => simp
    | succ n ih =>
      have hx0 : x ≠ 0 := by
        intro he
        exact hx (by rw [he, map_zero])
      obtain ⟨q, rfl⟩ := dvd_of_primary_annihilation hf hx0 h hp
      rw [pow_succ']
      apply mul_dvd_mul_left
      by_cases hn : n = 0
      · simp [hn]
      apply ih (x := aeval A f x)
      · rw [← Module.End.mul_apply, ← pow_succ]
        exact h
      · rw [← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
        exact hx
      · rw [mul_comm, map_mul, Module.End.mul_apply] at hp
        exact hp
  · rintro ⟨q, rfl⟩
    rw [mul_comm, map_mul, map_pow, Module.End.mul_apply, h, map_zero]

/-- The orbit before the first relation of primary order is linearly independent. -/
theorem primary_orbit_linearIndependent (hf : Irreducible f)
    (h : (aeval A f ^ m) x = 0) (hx : (aeval A f ^ (m-1)) x ≠ 0) :
    LinearIndependent K (fun i : Fin (m * f.natDegree) => (A ^ i.val) x) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let p : K[X] := ∑ j : Fin (m * f.natDegree), monomial j.val (c j)
  have he : aeval A p x = 0 := by
    simpa [p, map_sum, LinearMap.sum_apply, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Module.End.mul_apply] using hc
  have hp : p = 0 := by
    by_contra hn
    have hl := natDegree_le_of_dvd ((primary_annihilator_iff hf h hx p).mp he) hn
    rw [natDegree_pow] at hl
    have hz : p.coeff p.natDegree = 0 := by
      change (∑ j : Fin (m * f.natDegree), monomial j.val (c j)).coeff _ = 0
      rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j _
      rw [coeff_monomial, ite_eq_right (ne_of_lt (lt_of_lt_of_le j.isLt hl))]
    exact leadingCoeff_ne_zero.mpr hn hz
  have hci := congrArg (fun q : K[X] => q.coeff i.val) hp
  simpa [p, finsetSum_coeff, coeff_monomial, Fin.val_inj] using hci

/-- At the matching dimension, the orbit gives a basis of the whole module. -/
noncomputable def primaryOrbitBasis [FiniteDimensional K V] (hf : Irreducible f)
    (h : (aeval A f ^ m) x = 0) (hx : (aeval A f ^ (m-1)) x ≠ 0)
    (hd : m * f.natDegree = Module.finrank K V) :
    Module.Basis (Fin (m * f.natDegree)) K V :=
  basisOfLinearIndependentOfCardEqFinrank' _ (primary_orbit_linearIndependent hf h hx)
    ((Fintype.card_fin _).trans hd)

@[simp] theorem primaryOrbitBasis_apply [FiniteDimensional K V] (hf : Irreducible f)
    (h : (aeval A f ^ m) x = 0) (hx : (aeval A f ^ (m-1)) x ≠ 0)
    (hd : m * f.natDegree = Module.finrank K V) (i : Fin (m * f.natDegree)) :
    primaryOrbitBasis hf h hx hd i = (A ^ i.val) x := by
  simp [primaryOrbitBasis]

end Matrices
