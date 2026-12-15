module

public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.Data.Finset.Max

@[expose] public section


open MeasureTheory Function
open scoped ENNReal

namespace Matrices

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (level : ι → ℕ) {g : ι → (∀ i, X i) → ℝ≥0∞} {C : ι → ℝ≥0∞}

/-- Eliminate blocks in order of decreasing separation. Kernels at the same
level do not depend on one another's variables. -/
theorem triangular_marginal (hg : ∀ i, Measurable (g i))
    (ht : ∀ i j, j ≠ i → level j ≤ level i → ∀ x y, g j (update x i y) = g j x)
    (hC : ∀ i x, (∫⁻ y, g i (update x i y) ∂μ i) = C i)
    (s : Finset ι) (x : ∀ i, X i) :
    lmarginal μ s (fun z => ∏ i ∈ s, g i z) x = ∏ i ∈ s, C i := by
  have hm (t : Finset ι) : Measurable (fun z => ∏ i ∈ t, g i z) :=
    Finset.measurable_prod t (fun i _ => hg i)
  induction s using Finset.induction_on_max_value level with
  | empty => simp
  | insert i s hi hmax ih =>
    rw [lmarginal_insert' _ (hm _) hi, Finset.prod_insert hi]
    have he (z : ∀ i, X i) :
        (∫⁻ y, ∏ j ∈ insert i s, g j (update z i y) ∂μ i) = C i * ∏ j ∈ s, g j z := by
      have hp (y : X i) : (∏ j ∈ s, g j (update z i y)) = ∏ j ∈ s, g j z :=
        Finset.prod_congr rfl fun j hj =>
          ht i j (fun h => hi (h ▸ hj)) (hmax j hj) z y
      simp only [Finset.prod_insert hi, hp]
      have hslice : Measurable (fun y => g i (update z i y)) := (hg i).comp (measurable_update z)
      rw [lintegral_mul_const _ hslice, hC]
    simp only [he]
    rw [← ih]
    unfold lmarginal
    exact lintegral_const_mul _ ((hm s).comp measurable_updateFinset)

/-- The product integral of triangular kernels is the product of their fibre masses. -/
theorem triangular_average [Fintype ι] [∀ i, Nonempty (X i)] (hg : ∀ i, Measurable (g i))
    (ht : ∀ i j, j ≠ i → level j ≤ level i → ∀ x y, g j (update x i y) = g j x)
    (hC : ∀ i x, (∫⁻ y, g i (update x i y) ∂μ i) = C i) :
    (∫⁻ z, ∏ i, g i z ∂Measure.pi μ) = ∏ i, C i := by
  simpa only [lmarginal_univ] using
    triangular_marginal μ level hg ht hC Finset.univ (fun i => Classical.arbitrary (X i))

end Matrices
