module

public import Matrices.RestrictedPieceInclusion
public import Matrices.OpenHaarNormalization
public import Matrices.CompactGroupProbability
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

namespace Matrices
open Set Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section

variable {ι : Type*} [Countable ι] (G : ι → Type*) [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, SecondCountableTopology (G i)] [∀ i, LocallyCompactSpace (G i)]
    [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    (K : ∀ i, Subgroup (G i)) [∀ i, CompactSpace (K i)]
    (hK : ∀ i, IsOpen (K i : Set (G i))) (S : Finset ι)

abbrev RestrictedTail := ∀ i : {i : ι // i ∉ S}, K i.val
abbrev RestrictedTotal := RestrictedProduct G (fun i => (K i : Set (G i))) cofinite

local instance cylinderSubgroup_borel (i : ι) : BorelSpace (K i) :=
  inferInstanceAs (BorelSpace {x : G i // x ∈ K i})
local instance cylinderSubgroup_secondCountable (i : ι) : SecondCountableTopology (K i) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance cylinderTail_borel : BorelSpace (RestrictedTail G K S) := by
  change BorelSpace (∀ i : {i : ι // i ∉ S}, K i.val)
  infer_instance

variable [MeasurableSpace (RestrictedTotal G K)] [BorelSpace (RestrictedTotal G K)]
    [SecondCountableTopology (RestrictedTotal G K)]
    (μ : Measure (RestrictedTotal G K)) [μ.IsHaarMeasure]
    (ν : ∀ i, Measure (G i)) [∀ i, (ν i).IsHaarMeasure]
    (hν : ∀ i, ν i (K i) = 1)
    (hμ : μ {g : RestrictedTotal G K | ∀ i, g i ∈ K i} = 1)

include hK hν hμ in
 theorem restricted_haar_cylinder :
    μ.comap (restrictedProductChart G K S) =
      (Measure.pi (fun i : S => ν i.val)).prod (compactGroupHaar (RestrictedTail G K S)) := by
  have hfact : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨hK⟩
  have hgroup : IsTopologicalGroup (RestrictedTotal G K) := by
    apply RestrictedProduct.isTopologicalGroup
  let C := (Set.pi univ (fun i : S => (K i.val : Set (G i.val)))) ×ˢ
    (univ : Set (RestrictedTail G K S))
  apply openHaar_normalization μ
    ((Measure.pi (fun i : S => ν i.val)).prod (compactGroupHaar (RestrictedTail G K S)))
    (restrictedProductChart G K S) (restrictedProductChart_open G K S hK) C
  · rw [Measure.prod_prod,Measure.pi_pi,measure_univ,mul_one]
    simp only [hν,Finset.prod_const_one]
  · rw [show restrictedProductChart G K S '' C =
        {g : RestrictedTotal G K | ∀ i, g i ∈ K i} from restrictedProductChart_standard G K S]
    exact hμ

end
end Matrices
