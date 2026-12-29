module

public import Proofs

@[expose] public section
open Matrix Convexity
namespace BoundaryMinors

/-- An elementary incidence matrix has determinant of absolute value at most one. -/
theorem unit_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : ∀ i, Atom (M i)) :
    |M.det| ≤ 1 := by
  exact unimodular M h

/-- Improved determinant bound on every admissible collapsed minor. -/
theorem minor_bound {F I : Type*} [Fintype F] [DecidableEq F] {n P J : ℕ}
    (hn : 0 < n) (l : J ≤ P)
    (B : Matrix I F ℤ) (h : Boundary P J B)
    (s : Fin n → I) (c : F → Option (Fin n)) (g : Good J c) :
    |(minor B s c).det| ≤ (P : ℤ)^n - (J : ℤ)^n := by
  exact compressed_bound hn l B h s c g

/-- Divisibility at sufficient precision gives an integral cycle agreeing modulo p. -/
theorem lift_mod_prime {F I : Type*} [DecidableEq F] {p P J k : ℕ}
    [Fintype I] (hp : p.Prime) (l : J < P) (h : 2 ≤ P)
    (B : Matrix I F ℤ) (e : Boundary P J B)
    (large : D P J (Fintype.card I) < (p:ℤ)^k)
    (x : I → ℤ) (hx : ∀ i, (p:ℤ)^k ∣ (x ᵥ* B) i) :
    ∃ y : I → ℤ, y ᵥ* B = 0 ∧ ∀ i, (p:ℤ) ∣ y i - x i := by
  exact lift_any hp l h B e large x hx

/-- The face-count assumptions hold for arbitrary alternating boundaries. -/
theorem alternating_structure {F X : Type*} [DecidableEq F] (n : ℕ) (f : X → ℕ → F) :
    Boundary (slots n) (pairs n) (alternating n f) := by
  exact alternating_bound n f

/-- The two prime thresholds on all continuous singular simplices with a specified degree test. -/
theorem singular_thresholds {X : Type*} [TopologicalSpace X] {n p V N : ℕ} [Fact p.Prime]
    (dim : 2 ≤ n+1) (w : Simplex X (n+1) → ℤ)
    (e : Least (boundary X n) w (ZMod p) N) (v : Least (boundary X n) w ℚ V) :
    (threshold (n+1) (V-1) < (p:ℤ) →
      V ≤ N ∧ Lower (boundary X n) w ℤ_[p] (V:ℝ) ∧ Lower (boundary X n) w ℚ_[p] (V:ℝ)) ∧
    (threshold (n+1) N < (p:ℤ) →
      V ≤ N ∧ Optimum (boundary X n) w ℤ_[p] (N:ℝ) ∧ Optimum (boundary X n) w ℚ_[p] (N:ℝ)) := by
  exact comparison dim w e v

/-- At arbitrary primes, either the modular size lifts or both costs have the stated gap under the indicated hypotheses. -/
theorem singular_gap {X : Type*} [TopologicalSpace X] {n p N k : ℕ} [Fact p.Prime]
    (dim : 2 ≤ n+1) (w : Simplex X (n+1) → ℤ)
    (e : Least (boundary X n) w (ZMod p) N) (t : threshold (n+1) N < (p:ℤ)^(k+1)) :
    (∃ (I : Type) (_inst : Fintype I) (s : I → Simplex X (n+1)) (x : I → ℤ_[p]),
      Fintype.card I = N ∧ Fundamental (boundary X n) w s x) ∨
    (Lower (boundary X n) w ℤ_[p] (N+(p:ℝ)^(-(k:ℤ))) ∧
      (N+(p:ℝ)^(-(k:ℤ)) ≤ p → Lower (boundary X n) w ℚ_[p] (N+(p:ℝ)^(-(k:ℤ))))) := by
  exact gap_singular dim w e t

end BoundaryMinors
