module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.CharP.Defs

@[expose] public section

namespace Matrices

open Polynomial

variable {K : Type*} [Field K] {p : ℕ} [CharP K p]

/-- At every geometric point, the multiplicity modulo p of a nonzero polynomial
annihilated by D ordinary derivatives is less than D. -/
theorem sieve_derivative_residue {D : ℕ} {f : K[X]} (hp : 0 < p) (hf : f ≠ 0)
    (h : derivative^[D] f = 0) (y : K) :
    f.rootMultiplicity y % p < D := by
  induction D generalizing f with
  | zero => exact (hf h).elim
  | succ D ih =>
    by_contra! hle
    have hm : 0 < f.rootMultiplicity y := lt_of_lt_of_le
      (show 0 < f.rootMultiplicity y % p by omega) (Nat.mod_le _ _)
    have hnd : (f.rootMultiplicity y : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hpd
      rw [Nat.mod_eq_zero_of_dvd hpd] at hle
      omega
    have hr := (rootMultiplicity_pos hf).mp hm
    have hd := derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hr
      (mem_nonZeroDivisors_of_ne_zero hnd)
    have hn : derivative f ≠ 0 := by
      intro he
      have hh := (one_lt_rootMultiplicity_iff_isRoot hf).mpr
        ⟨hr, by rw [he]; simp [IsRoot]⟩
      rw [he, rootMultiplicity_zero] at hd
      omega
    rw [Function.iterate_succ_apply] at h
    have hh := ih hn h
    rw [hd] at hh
    let m := f.rootMultiplicity y
    have hs : (m-1) % p = m%p - 1 := by
      have ht : 1 ≤ m%p := by unfold m; omega
      have he : m-1 = (m%p - 1) + p * (m / p) := by
        have := Nat.mod_add_div m p
        omega
      rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt m hp; omega)]
    rw [hs] at hh
    unfold m at hh
    omega


lemma sieve_simple_power {f : K[X]} {y : K} (hy : f.rootMultiplicity y = 1)
    (e : ℕ) : (f^e).rootMultiplicity y = e := by
  have hf : f ≠ 0 := by intro he; simp [he] at hy
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hf) hf), ih, hy]

/-- The two blocks of the auxiliary polynomial have disjoint possible
multiplicities at any simple root of F. -/
theorem sieve_auxiliary_ne {D e : ℕ} (hD : D ≤ e) (he : e+D ≤ p)
    {A B F : K[X]} {y : K} (hy : F.rootMultiplicity y = 1)
    (hA : derivative^[D] A = 0) (hB : derivative^[D] B = 0)
    (hne : A ≠ 0 ∨ B ≠ 0) (hp : 0 < p) :
    A + B * F^e ≠ 0 := by
  intro hh
  have hf : F ≠ 0 := by intro hz; simp [hz] at hy
  have hb : B ≠ 0 := by
    intro hz
    simp [hz] at hh
    exact hne.elim (fun h => h hh) (fun h => h hz)
  have heq : -A = B * F^e := (neg_eq_iff_add_eq_zero.mpr hh)
  have ha : -A ≠ 0 := heq ▸ mul_ne_zero hb (pow_ne_zero _ hf)
  have hx := sieve_derivative_residue hp ha
    (by rw [iterate_derivative_neg, hA, neg_zero] : derivative^[D] (-A) = 0) y
  have hz := sieve_derivative_residue hp hb hB y
  rw [heq, rootMultiplicity_mul (mul_ne_zero hb (pow_ne_zero _ hf)),
    sieve_simple_power hy, ← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)] at hx
  omega

end Matrices
