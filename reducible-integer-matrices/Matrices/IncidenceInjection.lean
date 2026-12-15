module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


namespace Matrices
open scoped ENNReal

/-- A representative pair is enough for the averaging argument if the
pair recovers the original incidence. Multiple pairs are allowed. -/
theorem incidence_injection {I Γ K : Type*} [Fintype I]
    (encode : I → Γ × K) (recover : Γ × K → I) (hrec : ∀ i, recover (encode i) = i)
    (weight : Γ → K → ℝ≥0∞) (hw : ∀ i, 1 ≤ weight (encode i).1 (encode i).2) :
    (Fintype.card I : ℝ≥0∞) ≤ ∑' g, ∑' k, weight g k := by
  have hi : Function.Injective encode := Function.LeftInverse.injective hrec
  calc
    _ = ∑' _i : I, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑' i : I, weight (encode i).1 (encode i).2 := ENNReal.tsum_le_tsum hw
    _ ≤ ∑' p : Γ × K, weight p.1 p.2 := ENNReal.tsum_comp_le_tsum_of_injective hi (fun p : Γ × K => weight p.1 p.2)
    _ = _ := ENNReal.tsum_prod
end Matrices
