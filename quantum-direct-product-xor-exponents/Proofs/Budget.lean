module

public import Proofs.Pricing

/-! Query bounds for a prescribed exponential target. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X Y A : Type} [Fintype X]

def alberti (enc : X → Cube A) (R : X → Y → Prop) (p : Vec X) (a : ℝ) :=
  sSup {c | ∃ z : ℝ,0 < z ∧ z < 1 ∧ c = (Real.log a - Real.log (value enc R p z)) / (-2 * Real.log z)}

def maxCost (enc : X → Cube A) (R : X → Y → Prop) (a : ℝ) :=
  sSup {c | ∃ p,law p ∧ c = alberti enc R p a}

def meanCost (enc : X → Cube A) (R : X → Y → Prop) (p : Vec X) (a : ℝ) (n : ℕ) :=
  (↑(sInf {t : ℕ | ∃ f,Search enc R n t f ∧ a^n ≤ payoff p f}) : ℝ) / n

def sureCost (enc : X → Cube A) (R : X → Y → Prop) (a : ℝ) (n : ℕ) :=
  (↑(sInf {t : ℕ | ∃ f,Search enc R n t f ∧ ∀ x,a^n ≤ f x}) : ℝ) / n

end DirectProduct
