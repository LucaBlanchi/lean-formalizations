module

public import Matrices.SieveHalfStepanov
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Matrices

open Polynomial Finset

private lemma sieve_parameters {h : ℕ} (hh : 1 ≤ h) :
    6*h * (4*h + 100*h^2 + 6*h*h + 1) < 2 * (4*h * (100*h^2)) := by
  have ha : h ≤ h^2 := by nlinarith
  have hb : 6 * (4*h + 100*h^2 + 6*h*h + 1) < 800*h^2 := by nlinarith
  nlinarith [Nat.mul_lt_mul_of_pos_left hb hh]

private lemma sieve_square_count {h p e U V : ℕ} (hh : 1 ≤ h) (he : p = 2*e + 1)
    (hp : 1000*h^2 < p)
    (hu : U*(6*h) ≤ p*(4*h) + 100*h^2 + e*h) (hv : V ≤ h) :
    10 * (U+V) ≤ 9 * p := by
  have ha : h ≤ h^2 := by nlinarith
  have hb : 1000*h ≤ p := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6*h by omega)
  nlinarith [Nat.mul_le_mul_left h hv, Nat.mul_le_mul_left h hb,
    congrArg (fun t => t*h) he]

/-- At most nine tenths of the prime field give square values of a polynomial
with a simple geometric root. Zeros are included, even if the remaining roots
are multiple. The coefficient field may be any extension of the prime field. -/
theorem sieve_square_residues {K : Type*} [Field K] {p : ℕ} [CharP K p]
    {F : K[X]} {y : K} (hy : F.rootMultiplicity y = 1)
    (hp : Nat.Prime p) (hlarge : 1000*F.natDegree^2 < p)
    (S : Finset K)
    (hS : ∀ x ∈ S, x^p = x ∧ ∃ z : K, F.eval x = z^2 ∧ z^p = z) :
    10*S.card ≤ 9*p := by
  classical
  have hn : F ≠ 0 := by intro hf; simp [hf] at hy
  have hh : 1 ≤ F.natDegree := by
    have := sieve_multiplicity_bound (P := F) (M := 1) {y} (by simp [hy])
    simp at this
    omega
  have hb : F.natDegree ≤ F.natDegree ^ 2 := by nlinarith
  obtain ⟨e,he⟩ := hp.odd_of_ne_two (by omega)
  let A := S.filter fun x => F.eval x ≠ 0
  let B := S.filter fun x => ¬ F.eval x ≠ 0
  have hB : B.card ≤ F.natDegree := by
    have hb' : ∀ x ∈ B, 1 ≤ F.rootMultiplicity x := by
      intro x hx
      exact (rootMultiplicity_pos hn).mpr (not_not.mp (mem_filter.mp hx).2)
    simpa using sieve_multiplicity_bound B hb'
  have hA : ∀ x ∈ A, x^p = x ∧ F.eval x ≠ 0 ∧ F.eval x ^ e = 1 := by
    intro x hx
    obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
    obtain ⟨hx3,z,hz,hz'⟩ := hS x hx1
    refine ⟨hx3,hx2,?_⟩
    have hz0 : z ≠ 0 := by intro h; simp [h,hz] at hx2
    rw [hz, ← pow_mul]
    apply mul_right_cancel₀ hz0
    rw [← pow_succ, one_mul, ← he, hz']
  have hu := sieve_stepanov (I := 4*F.natDegree) (D := 100*F.natDegree^2) (M := 6*F.natDegree) hy hp.pos (e := e) (by omega) (by omega) (by omega)
    (sieve_parameters hh) A hA
  have heq : A.card + B.card = S.card := card_filter_add_card_filter_not _
  rw [← heq]
  exact sieve_square_count hh he hlarge hu hB

end Matrices
