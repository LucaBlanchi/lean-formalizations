module

public import Matrices.AdelicUnipotentNormalizer
public import Matrices.BiHaarInversion
public import Matrices.TwistedRightUnfold
public import Matrices.AdelicAdditiveTorusVector

@[expose] public section
namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
variable (K : Type*) [Field K] [NumberField K] {r : ℕ} (m : Fin r → ℕ)
instance adelicUnipotent_secondCountable : SecondCountableTopology (blockUnipotent m (AdeleRing (𝓞 K) K)) := by
  have h : SecondCountableTopology (UnipotentCoordinates m (AdeleRing (𝓞 K) K)) :=
    inferInstanceAs (SecondCountableTopology (∀ a : UpperPair r,
      Fin (m a.val.1) → Fin (m a.val.2) → AdeleRing (𝓞 K) K))
  exact (unipotentCoordinatesHomeomorph m (AdeleRing (𝓞 K) K)).symm.isEmbedding.secondCountableTopology
instance adelicUnipotent_locallyCompact : LocallyCompactSpace (blockUnipotent m (AdeleRing (𝓞 K) K)) := by
  have h : LocallyCompactSpace (UnipotentCoordinates m (AdeleRing (𝓞 K) K)) :=
    inferInstanceAs (LocallyCompactSpace (∀ a : UpperPair r,
      Fin (m a.val.1) → Fin (m a.val.2) → AdeleRing (𝓞 K) K))
  exact (unipotentCoordinatesHomeomorph m (AdeleRing (𝓞 K) K)).symm.isOpenEmbedding.locallyCompactSpace
instance adelicUnipotentHaar_inv : (adelicUnipotentHaar K m).IsInvInvariant := biHaar_inversion _
instance adelicUnipotentHaar_sigmaFinite : SigmaFinite (adelicUnipotentHaar K m) := inferInstance
local instance unipotentRightK_countable : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
local instance unipotentRightRational_countable : Countable (blockUnipotent m K) := by
  have h : Countable (UnipotentCoordinates m K) :=
    inferInstanceAs (Countable (∀ a : UpperPair r,Fin (m a.val.1) → Fin (m a.val.2) → K))
  exact (unipotentCoordinatesEquiv m K).symm.injective.countable
def rationalUnipotentDiagonalEquiv (d : Prescribed.BlockGL m K) : blockUnipotent m K ≃* blockUnipotent m K where
  toFun := unipotentDiagonalConj m d
  invFun := unipotentDiagonalConj m d⁻¹
  left_inv := unipotentDiagonalConj_inv m d
  right_inv u := by simpa only [inv_inv] using unipotentDiagonalConj_inv m d⁻¹ u
  map_mul' := unipotentDiagonalConj_mul m d

theorem adelicUnipotent_right_unfold {f : blockUnipotent m (AdeleRing (𝓞 K) K) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ u in Inv.inv ⁻¹' adelicUnipotentCell K m,∑' v : blockUnipotent m K,
      f (u*unipotentMap m (algebraMap K (AdeleRing (𝓞 K) K)) v) ∂adelicUnipotentHaar K m =
        ∫⁻ u,f u ∂adelicUnipotentHaar K m :=
  rational_right_unfold _ (unipotentMap_injective m _ (diagonalAdele_injective K)) _ _
    (adelicUnipotentCell_measurable K m) (adelicUnipotent_exact K m) hf

theorem adelicUnipotent_twisted_unfold (d : Prescribed.BlockGL m K)
    {f : blockUnipotent m (AdeleRing (𝓞 K) K) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u in Inv.inv ⁻¹' adelicUnipotentCell K m,∑' v : blockUnipotent m K,
      f (adelicUnipotentDiagonal K m d u*unipotentMap m (algebraMap K (AdeleRing (𝓞 K) K)) v)
        ∂adelicUnipotentHaar K m = ∫⁻ u,f u ∂adelicUnipotentHaar K m := by
  exact twisted_right_unfold _ (unipotentMap_injective m _ (diagonalAdele_injective K)) _ _
    (adelicUnipotentCell_measurable K m) (adelicUnipotent_exact K m)
    (adelicUnipotentDiagonalEquiv K m d).toMonoidHom (rationalUnipotentDiagonalEquiv K m d)
    (adelicUnipotentDiagonal_preserving K m d)
    (fun v => (unipotentDiagonalConj_map m (algebraMap K (AdeleRing (𝓞 K) K)) d v).symm) hf
end
end Matrices
