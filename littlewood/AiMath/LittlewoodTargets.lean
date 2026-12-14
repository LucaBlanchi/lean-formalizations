module

public import AiMath.LittlewoodModel
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- The normalized reciprocal used in the manuscript. -/
noncomputable def normalizedReciprocal (p : ℤ[X]) : ℤ[X] :=
  C (p.coeff 0) * p.reverse

/-- Competitors range over every monic integer polynomial of the same degree,
including polynomials whose coefficients are not signs. -/
def HasIntegralCompetitor (n : ℕ) (p : ℤ[X]) : Prop :=
  ∃ q : ℤ[X], q.Monic ∧ q.natDegree = n ∧
    q*q.reverse = p*p.reverse ∧ q ≠ p ∧ q ≠ normalizedReciprocal p

noncomputable def competitorCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Bool =>
    HasIntegralCompetitor n (signPolynomial w))).card

/-- Exact full target corresponding to Theorem 1.3. This definition is not a
proof. Its eventual proof must not assume a bound on the competitor's alphabet,
a supplied factorization, a valid exposure tree or an asymptotic count. -/
def Theorem13 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
    (competitorCount n : ℝ) / 2^n ≤ C * Real.exp (-c*n)
end AiMath.Littlewood
