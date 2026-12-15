module

public import Matrices.AdelicAdditivePrincipal
public import Matrices.AdelicAdditiveArchPreserve

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n a : ℕ}
    (u : (Fin n → ℚ) ≃ₗ[ℚ] (Fin a → K))

def archCoordinates : (Fin a → InfiniteAdeleRing K) ≃+ (Fin n → ℝ) :=
  (AddEquiv.piCongrRight (fun _ : Fin a => (InfiniteAdeleRing.ringEquiv_mixedSpace K).toAddEquiv)).trans
    (((coordPlaces K a).trans (extendedCoordinates u).symm).toAddEquiv)

theorem archCoordinates_continuous : Continuous (archCoordinates u) :=
  ((coordPlaces K a).trans (extendedCoordinates u).symm).continuous_of_finiteDimensional.comp
    (continuous_pi fun i => (additiveInfinityHomeomorph K).continuous.comp (continuous_apply i))

theorem archCoordinates_symm_continuous : Continuous (archCoordinates u).symm :=
  (continuous_pi fun i => (additiveInfinityHomeomorph K).symm.continuous.comp
    (continuous_apply i)).comp
      (((coordPlaces K a).trans (extendedCoordinates u).symm).symm.continuous_of_finiteDimensional)

theorem archCoordinates_mulVec (g : ArchAdelicGL K a) (x : Fin a → InfiniteAdeleRing K) :
    archCoordinates u (g.val *ᵥ x) = (archAction u g).val *ᵥ archCoordinates u x := by
  apply (extendedCoordinates u).injective
  change _ = extendedCoordinates u (placeMatrix u (archGLSplit K a g) *ᵥ _)
  rw [placeMatrix_apply]
  have he (y : Fin a → InfiniteAdeleRing K) :
      extendedCoordinates u (archCoordinates u y) =
        coordPlaces K a (fun i => (InfiniteAdeleRing.ringEquiv_mixedSpace K) (y i)) :=
    (extendedCoordinates u).apply_symm_apply _
  rw [he,he]
  have H (i : Fin a) := (InfiniteAdeleRing.ringEquiv_mixedSpace K).toRingHom.map_mulVec g.val x i
  apply Prod.ext
  · funext w i
    exact (congrArg (fun z : mixedEmbedding.mixedSpace K => z.1 w) (H i)).trans (by
      simp only [Matrix.mulVec,dotProduct,Prod.fst_sum,Finset.sum_apply,Prod.fst_mul,Pi.mul_apply]
      rfl)
  · funext w i
    exact (congrArg (fun z : mixedEmbedding.mixedSpace K => z.2 w) (H i)).trans (by
      simp only [Matrix.mulVec,dotProduct,Prod.snd_sum,Finset.sum_apply,Prod.snd_mul,Pi.mul_apply]
      rfl)

end
end Matrices.Prescribed
