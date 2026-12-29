module

public import Proofs.Base
public import Proofs.Circuit

@[expose] public noncomputable section

namespace Mnev
variable {N K E : Type}

/-- Normalized planar realizations, with the chosen positive basis. -/
def Realizes (a b c : E) (χ : E → E → E → Ordering) (p : E → ℝ × ℝ) :=
  p a = (0,0) ∧ p b = (1,0) ∧ p c = (0,1) ∧ ∀ i j k, orient (p i) (p j) (p k) = χ i j k

/-- All rank-three chirotope axioms are local on at most six labels.
We require the stronger, directly geometric form. -/
def LocalSix (χ : E → E → E → Ordering) :=
  ∀ s : Finset E, s.card ≤ 6 → ∃ p : E → ℝ × ℝ,
    ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, orient (p i) (p j) (p k) = χ i j k

def Unchanged (t : K → Fin 3 → E) (i j k : E) :=
  ∀ l, ¬∀ n, t l n = i ∨ t l n = j ∨ t l n = k

/-- Projective coordinate on the base in the normalized chart. -/
def abscissa (p : ℝ × ℝ) : ℝ := p.2 / (1 - p.1 - p.2)

def valid_readout (u : E) (r : N → Fin 4 → E) (p : E → ℝ × ℝ) :=
  0 < 1 - (p u).1 - (p u).2 ∧ 0 < abscissa (p u) ∧
  ∀ i j, 0 < 1 - (p (r i j)).1 - (p (r i j)).2

def decode (u : E) (r : N → Fin 4 → E) (p : E → ℝ × ℝ) (i : N) :=
  (abscissa (p (r i 0)) - abscissa (p (r i 1))) / abscissa (p u) -
    (abscissa (p (r i 2)) - abscissa (p (r i 3))) / abscissa (p u)

/-- One family of tables for all sign conditions. Impossible sign conditions
still define simple rank-three tables with acyclic local realizations. -/
def Partition (f : K → MvPolynomial N ℤ) (a b c u : E) (r : N → Fin 4 → E)
    (t : K → Fin 3 → E) (χ : (K → Ordering) → E → E → E → Ordering) :=
  Function.Injective (Function.uncurry t) ∧
  (∀ l n, t l n ≠ a ∧ t l n ≠ b ∧ t l n ≠ c) ∧
  (∀ σ, χ σ a b c = .gt) ∧
  (∀ σ i j, i ≠ j → χ σ i j a ≠ .eq ∨ χ σ i j b ≠ .eq ∨ χ σ i j c ≠ .eq) ∧
  (∀ σ, LocalSix (χ σ)) ∧
  (∀ σ l, χ σ (t l 0) (t l 1) (t l 2) = σ l) ∧
  (∀ σ τ i j k, Unchanged t i j k → χ σ i j k = χ τ i j k) ∧
  (∀ σ p, Realizes a b c (χ σ) p → valid_readout u r p ∧
    ∀ l, sgn (value (f l) (decode u r p)) = σ l) ∧
  ∀ x : N → ℝ, ∃ p, Realizes a b c (χ (fun l => sgn (value (f l) x))) p ∧ decode u r p = x

end Mnev
