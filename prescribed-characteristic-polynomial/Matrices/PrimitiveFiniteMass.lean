module

public import Matrices.PrimitiveFiniteProbability
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section

namespace Matrices
open Set MeasureTheory NumberField IsDedekindDomain Finset
open scoped Classical ENNReal
noncomputable section

variable (K : Type*) [Field K] [NumberField K] (a : ℕ)
local instance primitiveMass_places_countable : Countable (HeightOneSpectrum (𝓞 K)) :=
  finite_places_countable (𝓞 K) K

def primitiveIntegralSet : Set (Fin a → IntegralAdeles K) :=
  {x | ∀ v, ∃ i : Fin a, IsUnit (x i v)}

def partialPrimitiveIntegralSet (S : Finset (HeightOneSpectrum (𝓞 K))) : Set (Fin a → IntegralAdeles K) :=
  {x | ∀ v ∈ S, ∃ i : Fin a, IsUnit (x i v)}

def primitiveLowerConstant : ℝ :=
  Real.exp (-2*(Module.finrank ℤ (𝓞 K):ℝ)*(∑' q : ℕ, 1/(q:ℝ)^2))

 theorem partialPrimitiveIntegralSet_measurable (S : Finset (HeightOneSpectrum (𝓞 K))) :
    MeasurableSet (partialPrimitiveIntegralSet K a S) := by
  have he : partialPrimitiveIntegralSet K a S =
      (integralResidueVector K a S) ⁻¹' (finitePrimitiveResidues K a S : Set _) := by
    ext x
    exact (integralResidueVector_good K a S x).symm
  rw [he]
  exact (Set.toFinite _).measurableSet.preimage (integralResidueVector_measurable K a S)

 theorem primitiveIntegralSet_eq_iInter : primitiveIntegralSet K a =
    ⋂ S : Finset (HeightOneSpectrum (𝓞 K)), partialPrimitiveIntegralSet K a S := by
  ext x
  simp only [primitiveIntegralSet,partialPrimitiveIntegralSet,mem_ofPred_eq,mem_iInter]
  constructor
  · intro h S v _
    exact h v
  · intro h v
    exact h {v} v (by simp)

 theorem primitiveIntegralSet_measurable : MeasurableSet (primitiveIntegralSet K a) := by
  rw [primitiveIntegralSet_eq_iInter]
  exact MeasurableSet.iInter (partialPrimitiveIntegralSet_measurable K a)

 theorem primitiveIntegralSet_lower (ha : 2 ≤ a) :
    ENNReal.ofReal (primitiveLowerConstant K) ≤ integralVectorMeasure K a (primitiveIntegralSet K a) := by
  have hanti : Antitone (partialPrimitiveIntegralSet K a) := by
    intro S T hST x hx v hv
    exact hx v (hST hv)
  rw [primitiveIntegralSet_eq_iInter,hanti.measure_iInter
    (fun S => (partialPrimitiveIntegralSet_measurable K a S).nullMeasurableSet)
    ⟨∅,(measure_lt_top (integralVectorMeasure K a) _).ne⟩]
  apply le_iInf
  intro S
  have hreal : primitiveLowerConstant K ≤
      (integralVectorMeasure K a (partialPrimitiveIntegralSet K a S)).toReal := by
    rw [partialPrimitiveIntegralSet,finitePrimitive_probability]
    rw [Finset.prod_coe_sort S (fun v : HeightOneSpectrum (𝓞 K) =>
      1-1/(v.asIdeal.absNorm:ℝ)^a)]
    exact finite_norm_product_lower a ha S
  exact (ENNReal.ofReal_le_ofReal hreal).trans_eq
    (ENNReal.ofReal_toReal (measure_lt_top (integralVectorMeasure K a) _).ne)

 theorem primitiveIntegralSet_image : integralVectorMap K a '' primitiveIntegralSet K a =
    {x : Fin a → FiniteAdeleRing (𝓞 K) K | localPrimitive x} := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,fun _ => rfl,hz⟩
  · rintro ⟨z,hz,hgood⟩
    exact ⟨z,hgood,funext hz⟩

 theorem primitiveFinite_mass (ha : 2 ≤ a) :
    ENNReal.ofReal (primitiveLowerConstant K) ≤
      (Measure.pi (fun _ : Fin a => additiveFiniteHaar (𝓞 K) K)) {x | localPrimitive x} ∧
      (Measure.pi (fun _ : Fin a => additiveFiniteHaar (𝓞 K) K)) {x | localPrimitive x} ≤ 1 := by
  have he := integralVectorMeasure_apply K a (primitiveIntegralSet K a)
  rw [primitiveIntegralSet_image] at he
  rw [←he]
  exact ⟨primitiveIntegralSet_lower K a ha,(measure_mono (subset_univ _)).trans_eq (measure_univ)⟩


 theorem localPrimitive_measurable :
    MeasurableSet {x : Fin a → FiniteAdeleRing (𝓞 K) K | localPrimitive x} := by
  rw [←primitiveIntegralSet_image]
  exact (integralVectorMap_measurableEmbedding K a).measurableSet_image'
    (primitiveIntegralSet_measurable K a)

 theorem primitiveFinite_mass_pos (ha : 2 ≤ a) :
    0 < (Measure.pi (fun _ : Fin a => additiveFiniteHaar (𝓞 K) K)) {x | localPrimitive x} :=
  (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le (primitiveFinite_mass K a ha).1

end
end Matrices
