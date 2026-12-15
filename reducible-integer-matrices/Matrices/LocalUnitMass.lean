module

public import Matrices.EmbeddedAdditiveProbability
public import Matrices.LocalResidueCard
public import Matrices.LocalAdicHaar

@[expose] public section

namespace Matrices
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure]
    (O : Subring F) [IsLocalRing O] [Fintype (IsLocalRing.ResidueField O)]
    [MeasurableSpace (IsLocalRing.ResidueField O)]
    [MeasurableSingletonClass (IsLocalRing.ResidueField O)]
    [MeasurableAdd (IsLocalRing.ResidueField O)]
    (ho : IsOpen (O : Set F)) (hO : ν (O : Set F) = 1)

include ho hO in
 theorem compactSubring_unit_mass (hm : Measurable (IsLocalRing.residue O)) :
    (ν.comap (Subtype.val : O → F)) {x : O | IsUnit x} =
      (Fintype.card (IsLocalRing.ResidueField O)-1 : ℕ) *
        (Fintype.card (IsLocalRing.ResidueField O) : ℝ≥0∞)⁻¹ := by
  have hj : MeasurableEmbedding (Subtype.val : O → F) := MeasurableEmbedding.subtype_coe ho.measurableSet
  let j : O →+ F := O.subtype.toAddMonoidHom
  have hjfun : (j : O → F) = Subtype.val := rfl
  have hμ : (ν.comap j).IsAddLeftInvariant := embeddedAdditive_leftInvariant ν j hj
  have hp : IsProbabilityMeasure (ν.comap j) := by
    apply embeddedAdditive_probability ν j hj
    rw [hjfun]
    have hrange : range (Subtype.val : O → F) = (O : Set F) := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩;exact y.property
      · intro hx;exact ⟨⟨x,hx⟩,rfl⟩
    rw [hrange]
    exact hO
  have he := finite_pushforward_finset (ν.comap j) (IsLocalRing.residue O).toAddMonoidHom
    hm (IsLocalRing.residue_surjective (R:=O)) (Finset.univ.erase 0)
  have hs : (IsLocalRing.residue O).toAddMonoidHom ⁻¹' ((Finset.univ.erase 0 : Finset (IsLocalRing.ResidueField O)) :
      Set (IsLocalRing.ResidueField O)) = {x : O | IsUnit x} := by
    ext x
    simp
  rw [hs,hjfun] at he
  simpa only [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ] using he

end
end Matrices
