module

public import Matrices.PrescribedOverlapCount

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem overlap_tsum (hn : Fintype.card ι = n) (x : Ambient ι) {α β : Type*}
    (η : α → GL ι ℚ) (M : α → β)
    (hi : ∀ a b, M a = M b → η a = η b → a = b)
    (f : α → ℝ≥0∞) (V : β → ℝ≥0∞)
    (hs : ∀ a,f a ≠ 0 → smallAmbient n (x * (ambientPrincipal ι (η a))⁻¹))
    (hf : ∀ a,f a ≤ V (M a)) :
    (∑' a,f a) ≤ (overlapCost n : ℝ≥0∞) * ∑' b,V b := by
  classical
  rw [← ENNReal.tsum_fiberwise f M,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun t => ?_
  let s := t.filter (fun a => f a.val ≠ 0)
  have he (a : s) : M a.val.val = y := a.val.property
  have hh : Function.Injective (fun a : s => η a.val.val) := by
    intro a b hab
    exact Subtype.ext (Subtype.ext (hi _ _ ((he a).trans (he b).symm) hab))
  have hc : s.card ≤ overlapCost n := by
    rw [← Fintype.card_coe]
    exact overlap_card hn x _ hh (fun a => hs _ (Finset.mem_filter.mp a.property).2)
  calc
    _ = ∑ a ∈ s, f a.val := by
      exact (Finset.sum_subset (Finset.filter_subset _ _) fun a h h' =>
        Classical.byContradiction fun ha => h' (Finset.mem_filter.mpr ⟨h,ha⟩)).symm
    _ ≤ ∑ _ ∈ s,V y := by
      apply Finset.sum_le_sum
      intro a ha
      simpa only [show M a.val = y from a.property] using hf a.val
    _ = (s.card : ℝ≥0∞) * V y := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_left (by exact_mod_cast hc) _

end
end Matrices.Prescribed
