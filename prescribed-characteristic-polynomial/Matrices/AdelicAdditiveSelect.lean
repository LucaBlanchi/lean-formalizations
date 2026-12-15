module

public import Matrices.AdelicAdditiveModulus
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def additiveSelect {M : Type*} [Monoid M] : M → Mˣ :=
  fun x => if h : IsUnit x then h.unit else 1

theorem additiveSelect_val {M : Type*} [Monoid M] {x : M} (h : IsUnit x) :
    (additiveSelect x).val = x := by simp [additiveSelect,h]

theorem additiveSelect_measurable {M : Type*} [Monoid M] [TopologicalSpace M] [T2Space M]
    [ContinuousMul M] [MeasurableSpace M] [BorelSpace M]
    [LocallyCompactSpace Mˣ] [SecondCountableTopology Mˣ]
    [MeasurableSpace Mˣ] [BorelSpace Mˣ] : Measurable (additiveSelect (M:=M)) := by
  have hm (s : Set Mˣ) (hs : IsClosed s) : MeasurableSet (Units.val '' s) := by
    have hc : IsSigmaCompact s := isSigmaCompact_univ.of_isClosed_subset hs (Set.subset_univ _)
    obtain ⟨k,hk,he⟩ := hc.image Units.continuous_val
    rw [← he]
    exact MeasurableSet.iUnion (fun i => (hk i).measurableSet)
  apply measurable_of_isClosed
  intro s hs
  have he : additiveSelect ⁻¹' s = (Units.val '' s) ∪
      (if (1:Mˣ) ∈ s then (Set.range Units.val)ᶜ else ∅) := by
    ext x
    by_cases h : IsUnit x
    · obtain ⟨u,rfl⟩ := h
      have hh : additiveSelect u.val = u := Units.ext (additiveSelect_val u.isUnit)
      simp [hh,Set.mem_image,Units.ext_iff.symm]
    · have h' : x ∉ Set.range Units.val := h
      have ht : x ∉ Units.val '' s := fun ⟨u,_,hu⟩ => h' ⟨u,hu⟩
      split <;> simp_all [additiveSelect]
  rw [he]
  refine (hm s hs).union ?_
  split
  · rw [← Set.image_univ]
    exact (hm _ isClosed_univ).compl
  · exact MeasurableSet.empty

def additiveInv (x : AdeleRing (𝓞 K) K) := (additiveSelect x).inv

theorem additiveInv_measurable : Measurable (additiveInv (K:=K)) := by
  let A := AdeleRing (𝓞 K) K
  let : MeasurableSpace (Aˣ) := borel _
  have : BorelSpace (Aˣ) := ⟨rfl⟩
  have : SecondCountableTopology (Aᵐᵒᵖ) := MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (Aˣ) := Units.isEmbedding_embedProduct.secondCountableTopology
  have : LocallyCompactSpace (Aˣ) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  exact ((Units.continuous_val (M:=A)).comp continuous_inv).measurable.comp additiveSelect_measurable

theorem additiveSelectGL_measurable :
    @Measurable _ _ (borel (MatrixAdeles K n)) _ (additiveSelect (M:=MatrixAdeles K n)) := by
  let : MeasurableSpace (MatrixAdeles K n) := borel _
  have : BorelSpace (MatrixAdeles K n) := ⟨rfl⟩
  have := adelicGL_locallyCompact K n
  exact additiveSelect_measurable

end
end Matrices
