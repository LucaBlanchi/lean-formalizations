module

public import Matrices.PrescribedPlaces

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module MeasureTheory Polynomial
open scoped ENNReal
noncomputable section

variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] [DecidableEq ι] {a : ℕ}

theorem places_nonempty (E : Type) [Field E] [NumberField E] :
    Nonempty (RealPlaces E ⊕ ComplexPlaces E) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
  rcases InfinitePlace.isReal_or_isComplex w with h|h
  · exact ⟨Sum.inl ⟨w,h⟩⟩
  exact ⟨Sum.inr ⟨w,h⟩⟩

theorem place_realization (ha : 0 < a) (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E))
    (b : PowerBasis ℚ E) {B : Matrix ι ι ℚ} (hb : ∀ x,u (B *ᵥ x) = b.gen • u x) :
    Realization ((minpoly ℚ b.gen).map (algebraMap ℚ ℝ)) a (archPlacesHaar E a)
      (B.map (algebraMap ℚ ℝ)).mulVec (fun h => (placeMatrix u h).mulVec) := by
  let _ := places_nonempty E
  have hr := mixed_realization ha (powerMixed b).gen.1 (powerMixed b).gen.2 (powerMixed_nonreal b)
  rw [powerMixed_polynomial,powerMixed_gen] at hr
  exact hr.pull (extendedCoordinates u) (MeasurePreserving.id (archPlacesHaar E a))
    (extendedCoordinates_mul u hb) (placeMatrix_apply u)

def archCentral (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E))
    {B : Matrix ι ι ℚ} {θ : E} (hb : ∀ x,u (B *ᵥ x) = θ • u x) :
    Central (B.map (algebraMap ℚ ℝ)) (ArchAdelicGL E a) where
  act x := placeMatrix u (archGLSplit E a x)
  meas := (placeCentral u hb).meas.comp (archGLSplit E a).measurable
  regular _ := placeMatrix_regular _ _
  comm _ := placeMatrix_comm u hb _

theorem arch_split_preserving (E : Type) [Field E] [NumberField E] (a : ℕ) :
    MeasurePreserving (archGLSplit E a) (archAdelicHaar E a) (archPlacesHaar E a) := by
  refine ⟨(archGLSplit E a).measurable,?_⟩
  erw [archAdelicHaar,Measure.map_map (archGLSplit E a).measurable
    (archGLSplit E a).symm.measurable]
  change Measure.map ((archGLSplit E a) ∘ (archGLSplit E a).symm) (archPlacesHaar E a) = _
  rw [show (archGLSplit E a) ∘ (archGLSplit E a).symm = id by funext x;simp,Measure.map_id]

theorem arch_realization (ha : 0 < a) (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E))
    (b : PowerBasis ℚ E) {B : Matrix ι ι ℚ} (hb : ∀ x,u (B *ᵥ x) = b.gen • u x) :
    Realization ((minpoly ℚ b.gen).map (algebraMap ℚ ℝ)) a (archAdelicHaar E a)
      (B.map (algebraMap ℚ ℝ)).mulVec (fun h => ((archCentral u hb).act h).mulVec) :=
  (place_realization ha u b hb).pull (LinearEquiv.refl _ _) (arch_split_preserving E a)
    (fun _ => rfl) (fun _ _ => rfl)

theorem arch_bound (ha : 0 < a) (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E))
    (b : PowerBasis ℚ E) {B : Matrix ι ι ℚ} (hb : ∀ x,u (B *ᵥ x) = b.gen • u x)
    {n : ℕ} (hn : Fintype.card ι ≤ n) {T : ℝ} (ht : 0 < T) :
    (archCentral u hb).bound (archAdelicHaar E a) T
      (cost n (finrank ℚ E) * archFactor ((minpoly ℚ b.gen).map (algebraMap ℚ ℝ)) a T) := by
  have h := (arch_realization ha u b hb).bound (archCentral u hb)
    (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ b.gen)) hn ht
  rwa [natDegree_map,b.natDegree_minpoly,← b.finrank] at h

end
end Matrices.Prescribed
