module

public import Matrices.CellRadius
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section


namespace Matrices
open Module Submodule MeasureTheory
open scoped Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} {S : Set E} {q : ℝ}

def cosetRegion (L : Submodule ℤ E) (x : E) (q : ℝ) (K : Set E) : Set E :=
  {y | y ∈ K ∧ ∃ z ∈ L, x + q • z = y}

def scaledCell (S : Set E) (q : ℝ) (y : E) := (fun z => -y + z) ⁻¹' (q • S)

theorem scaledCell_iff (hq : 0 < q) (y z : E) :
    z ∈ scaledCell S q y ↔ q⁻¹ • (z-y) ∈ S := by
  change -y + z ∈ q • S ↔ _
  rw [add_comm, ← sub_eq_add_neg]
  constructor
  · rintro ⟨u,hu,he⟩
    rw [← he, inv_smul_smul₀ hq.ne']
    exact hu
  · exact fun hz => ⟨_,hz,smul_inv_smul₀ hq.ne' _⟩

theorem scaledCell_norm {R : ℝ} (hb : ∀ u ∈ S, ‖u‖ ≤ R) {y z : E}
    (hq : 0 < q) (hz : z ∈ scaledCell S q y) : ‖z-y‖ ≤ q*R := by
  have he := hb _ ((scaledCell_iff hq y z).mp hz)
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hq, inv_mul_le_iff₀ hq] at he
  exact he

theorem scaledCell_coset (hs : ExactCell L.toAddSubgroup S) (x : E)
    (hq : 0 < q) (z : E) :
    ∃! a : L, z ∈ scaledCell S q (x + q • (a:E)) := by
  have he (a : L) : z ∈ scaledCell S q (x + q • (a:E)) ↔
      (↑(-a) : E) + q⁻¹ • (z-x) ∈ S := by
    rw [scaledCell_iff hq, ← sub_sub, smul_sub, inv_smul_smul₀ hq.ne', sub_eq_add_neg, add_comm]
    rfl
  obtain ⟨a,ha,hu⟩ := hs (q⁻¹ • (z-x))
  refine ⟨-a, (he _).mpr ?_, fun c hc => ?_⟩
  · rw [neg_neg]
    exact ha
  · exact neg_eq_iff_eq_neg.mp (hu (-c) ((he _).mp hc))

theorem scaledCell_pairwise (hs : ExactCell L.toAddSubgroup S) (x : E)
    (hq : 0 < q) (K : Set E) :
    (cosetRegion L x q K).PairwiseDisjoint (scaledCell S q) := by
  rintro y ⟨_,a,ha,rfl⟩ y' ⟨_,b,hb,rfl⟩ h
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have he : (⟨a,ha⟩ : L) = ⟨b,hb⟩ := (scaledCell_coset hs x hq z).unique hz hz'
  exact h (by rw [show a = b from congrArg Subtype.val he])

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem scaledCell_measurable (hm : MeasurableSet S) (hq : 0 < q) (y : E) :
    MeasurableSet (scaledCell S q y) := by
  have he : scaledCell S q y = (fun z => q⁻¹ • (z-y)) ⁻¹' S := Set.ext (scaledCell_iff hq y)
  rw [he]
  exact hm.preimage (by fun_prop)

theorem scaledCell_measure (μ : Measure E) [μ.IsAddHaarMeasure] (hq : 0 < q) (y : E) :
    μ (scaledCell S q y) = ENNReal.ofReal (q^finrank ℝ E) * μ S := by
  rw [scaledCell, measure_preimage_add, Measure.addHaar_smul_of_nonneg μ hq.le]

end Matrices
