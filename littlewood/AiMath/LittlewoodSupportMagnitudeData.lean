module

public import AiMath.LittlewoodPositiveCompositionCount
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace AiMath.Littlewood
open scoped BigOperators Classical

/-- Choose the support, the signs at its positions, and positive magnitudes
in a fixed enumeration of the support. -/
abbrev SupportMagnitudeData (N s M : ℕ) :=
  Σ T : {T : Finset (Fin N) // T.card=s}, (T.val → Bool) × PositiveMagnitudes M s

theorem support_magnitude_data_card (N s M : ℕ) :
    Fintype.card (SupportMagnitudeData N s M)=
      N.choose s*2^s*Fintype.card (PositiveMagnitudes M s) := by
  simp only [SupportMagnitudeData,Fintype.card_sigma,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  have he (T : {T : Finset (Fin N) // T.card=s}) : 2^T.val.card=2^s := by rw [T.property]
  simp_rw [he]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_finset_len,Fintype.card_fin]
  exact (mul_assoc _ _ _).symm

theorem support_magnitude_data_card_le (N s M : ℕ) :
    Fintype.card (SupportMagnitudeData N s M)≤N.choose s*2^s*M.choose s := by
  rw [support_magnitude_data_card]
  exact Nat.mul_le_mul_left _ (positive_magnitudes_card_le M s)

#print axioms support_magnitude_data_card_le
end AiMath.Littlewood
