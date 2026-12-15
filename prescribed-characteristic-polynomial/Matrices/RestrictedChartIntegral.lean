module

public import Matrices.RestrictedHaarCylinder
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

namespace Matrices
open Set Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section

variable {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (K : ∀ i, Subgroup (G i)) (S : Finset ι)

omit [∀ i, TopologicalSpace (G i)] in
 theorem restrictedProductChart_range (g : RestrictedTotal G K) :
    g ∈ Set.range (restrictedProductChart G K S) ↔ ∀ i ∉ S, g i ∈ K i := by
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩ i hi
    rw [restrictedProductChart_apply,dite_eq_right hi]
    exact (y ⟨i,hi⟩).property
  · intro hg
    let gp : RestrictedPiece G K S := ⟨g.val,by intro i hi;exact hg i hi⟩
    refine ⟨restrictedPieceEquiv G K S gp,?_⟩
    change RestrictedProduct.inclusion G (fun i => (K i : Set (G i))) (finitePiece_le S)
      ((restrictedPieceEquiv G K S).symm ((restrictedPieceEquiv G K S) gp)) = g
    rw [MulEquiv.symm_apply_apply]
    ext i
    rfl

variable [Countable ι] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, SecondCountableTopology (G i)] [∀ i, LocallyCompactSpace (G i)]
    [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    [∀ i, CompactSpace (K i)]
    (hK : ∀ i, IsOpen (K i : Set (G i)))
    [MeasurableSpace (RestrictedTotal G K)] [BorelSpace (RestrictedTotal G K)]

local instance chartIntegralSubgroup_borel (i : ι) : BorelSpace (K i) :=
  inferInstanceAs (BorelSpace {x : G i // x ∈ K i})
local instance chartIntegralSubgroup_secondCountable (i : ι) : SecondCountableTopology (K i) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance chartIntegralTail_borel : BorelSpace (RestrictedTail G K S) := by
  change BorelSpace (∀ i : {i : ι // i ∉ S}, K i.val)
  infer_instance

include hK in
omit [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)]
    [∀ i, CompactSpace (K i)] in
 theorem restricted_chart_integral (μ : Measure (RestrictedTotal G K))
    (f : RestrictedTotal G K → ℝ≥0∞)
    (hf : ∀ g, (∃ i, i ∉ S ∧ g i ∉ K i) → f g = 0) :
    ∫⁻ g, f g ∂μ = ∫⁻ z, f (restrictedProductChart G K S z)
      ∂μ.comap (restrictedProductChart G K S) := by
  let j := restrictedProductChart G K S
  have hj : MeasurableEmbedding j := (restrictedProductChart_open G K S hK).measurableEmbedding
  calc
    ∫⁻ g, f g ∂μ = ∫⁻ g, (Set.range j).indicator f g ∂μ := by
      apply lintegral_congr
      intro g
      by_cases hg : g ∈ Set.range j
      · simp only [Set.indicator_of_mem hg]
      · rw [Set.indicator_of_notMem hg]
        apply hf
        have hn : ¬ ∀ i ∉ S, g i ∈ K i := by
          intro h
          exact hg ((restrictedProductChart_range G K S g).mpr h)
        push Not at hn
        exact hn
    _ = ∫⁻ g, f g ∂μ.restrict (Set.range j) := lintegral_indicator hj.measurableSet_range f
    _ = ∫⁻ g, f g ∂Measure.map j (μ.comap j) := by rw [hj.map_comap]
    _ = _ := hj.lintegral_map _

end
end Matrices
