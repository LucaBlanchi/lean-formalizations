module

public import Proofs.Definitions
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Algebra.Polynomial.Degree.Defs

@[expose] public section
namespace EhrhartCaps
variable {ι : Type}

def Grid (x : ι → ℝ) : Prop := ∀ i, ∃ z : ℤ, x i = z

def points (P : Set (ι → ℝ)) (n : ℕ) : Set (ι → ℝ) :=
  {x | Grid x ∧ ∃ y ∈ P, (n:ℝ) • y = x}

noncomputable def L (P : Set (ι → ℝ)) (n : ℕ) : ℚ := (points P n).ncard

/-- The generating points lie in the grid scaled down by D. -/
def Polytope (P : Set (ι → ℝ)) (D : ℕ) : Prop :=
  ∃ V : Finset (ι → ℝ), P = convexHull ℝ (V : Set (ι → ℝ)) ∧ ∀ x ∈ V, Grid ((D:ℝ) • x)

end EhrhartCaps
