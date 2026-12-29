module

public import Proofs.Profile
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
namespace EhrhartCaps
variable {ι : Type}

/-- Affine dimension, used only for nonempty faces. -/
noncomputable def dim (F : Set (ι → ℝ)) :=
  Module.finrank ℝ (affineSpan ℝ F).direction

def Face (P F : Set (ι → ℝ)) : Prop :=
  F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ P F

def Meets (F : Set (ι → ℝ)) (n : ℕ) : Prop :=
  ∃ x ∈ affineSpan ℝ F, Grid ((n:ℝ) • x)

/-- Exact McMullen indices, including all positive multiples as admissible dilations. -/
def Indices [Fintype ι] (m : ℕ → ℕ) (P : Set (ι → ℝ)) : Prop :=
  ∀ j ≤ Fintype.card ι, ∀ n : ℕ, 0 < n → (
    (∀ F, Face P F → dim F = j → Meets F n) ↔ m j ∣ n)

end EhrhartCaps
