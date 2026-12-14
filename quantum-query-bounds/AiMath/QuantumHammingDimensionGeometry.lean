module

public import AiMath.QuantumHammingRadialScalar
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

theorem radialBias_eq_dimension_sub_twice {n : ℕ} (x : Cube n) :
    radialBias x=(n:ℝ)-2*((colorSet x true).card:ℝ) := by
  have ht : ((colorSet x false).card:ℝ)+((colorSet x true).card:ℝ)=(n:ℝ) :=
    by exact_mod_cast color_card_total x
  unfold radialBias
  linarith

theorem radialBias_abs_le_dimension {n : ℕ} (x : Cube n) : |radialBias x| ≤ (n:ℝ) := by
  have ht : ((colorSet x false).card:ℝ)+((colorSet x true).card:ℝ)=(n:ℝ) :=
    by exact_mod_cast color_card_total x
  have h0 : (0:ℝ) ≤ ((colorSet x false).card:ℝ) := Nat.cast_nonneg _
  have h1 : (0:ℝ) ≤ ((colorSet x true).card:ℝ) := Nat.cast_nonneg _
  rw [abs_le,radialBias]
  constructor <;> linarith

/-- The finite radial dimension is exactly the physical minority wall. -/
theorem radialMinority_eq_wall {n : ℕ} (x : Cube n) :
    ((min (colorSet x false).card (colorSet x true).card:ℕ):ℝ)=
      ((n:ℝ)-|radialBias x|)/2 := by
  have ht : ((colorSet x false).card:ℝ)+((colorSet x true).card:ℝ)=(n:ℝ) :=
    by exact_mod_cast color_card_total x
  unfold radialBias
  by_cases hh : (colorSet x false).card ≤ (colorSet x true).card
  · have hhR : ((colorSet x false).card:ℝ) ≤ ((colorSet x true).card:ℝ) := by exact_mod_cast hh
    rw [min_eq_left hh,abs_of_nonpos (by linarith)]
    linarith
  · have hh' : (colorSet x true).card ≤ (colorSet x false).card := le_of_not_ge hh
    have hhR : ((colorSet x true).card:ℝ) ≤ ((colorSet x false).card:ℝ) := by exact_mod_cast hh'
    rw [min_eq_right hh',abs_of_nonneg (by linarith)]
    linarith

#print axioms radialBias_abs_le_dimension
#print axioms radialMinority_eq_wall
end
end AiMath.Quantum.Hamming
