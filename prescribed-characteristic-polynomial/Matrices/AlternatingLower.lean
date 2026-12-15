module

public import Matrices.AlternatingMany
public import Mathlib.Analysis.Asymptotics.Theta

@[expose] public section

namespace Matrices
open Finset Filter
noncomputable section

def alternatingLowerConstant : ℝ := 256^12 * 2 * altSeedMultiplicity

theorem alternating_rank_four_lower {T : ℝ} (ht : 64 ≤ T) :
    T^12 ≤ alternatingLowerConstant * (singularAlternatingRank 4 T).card := by
  let b := ⌊Real.sqrt (T/64)⌋₊
  have hb : 1 ≤ b := Nat.le_floor (by
    rw [Nat.cast_one,Real.one_le_sqrt];linarith)
  have hc : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h₁ : 64*(b:ℝ)^2 ≤ T := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg (T/64))) 2
    rw [Real.sq_sqrt (by linarith)] at hh
    unfold b
    linarith
  have h₂ : T ≤ 256*(b:ℝ)^2 := by
    have hh : Real.sqrt (T/64) ≤ 2*b := by
      have h : Real.sqrt (T/64) < b+1 := Nat.lt_floor_add_one _
      linarith
    have hh' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
    rw [Real.sq_sqrt (by linarith)] at hh'
    linarith
  have hs : singularAlternatingRank 4 (64*b^2) ⊆ singularAlternatingRank 4 T := by
    intro A h
    obtain ⟨hu,hr⟩ := mem_filter.mp h
    obtain ⟨ha,hb',hd⟩ := mem_singularAlternating.mp hu
    exact mem_filter.mpr ⟨mem_singularAlternating.mpr ⟨fun i j => (ha i j).trans h₁,hb',hd⟩,hr⟩
  have hcard := (goodSeeds_card_le b).trans (Nat.mul_le_mul_right _ (Finset.card_le_card hs))
  calc
    _ ≤ (256*(b:ℝ)^2)^12 := pow_le_pow_left₀ (by linarith) h₂ _
    _ = 256^12 * (b:ℝ)^24 := by ring
    _ ≤ 256^12 * (2*((goodSeeds b).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (goodSeeds_many hb) (by positivity)
    _ ≤ 256^12 * (2*((singularAlternatingRank 4 T).card * (altSeedMultiplicity : ℝ))) := by
      gcongr; exact_mod_cast hcard
    _ = _ := by unfold alternatingLowerConstant;ring

theorem singularAlternating_lower {T : ℝ} (ht : 64 ≤ T) :
    T^12 ≤ alternatingLowerConstant * (singularAlternating T).card := by
  refine (alternating_rank_four_lower ht).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  · unfold alternatingLowerConstant; positivity

theorem singularAlternating_isTheta :
    (fun T => ((singularAlternating T).card : ℝ)) =Θ[atTop] (fun T : ℝ => T^12) := by
  refine ⟨singularAlternating_isBigO,Asymptotics.IsBigO.of_bound alternatingLowerConstant ?_⟩
  filter_upwards [eventually_ge_atTop (64:ℝ)] with T ht
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact singularAlternating_lower ht

end
end Matrices
