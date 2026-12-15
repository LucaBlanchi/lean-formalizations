module

public import Matrices.BlockUnipotentMeasure
public import Matrices.BlockUnipotentRight

@[expose] public section
namespace Matrices
open Matrix MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
variable {r : ℕ} (m : Fin r → ℕ) (R : Type*) [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R]
local instance unipotentRightCoordinates_borel : BorelSpace (UnipotentCoordinates m R) :=
  inferInstanceAs (BorelSpace (∀ a : UpperPair r, Fin (m a.val.1) → Fin (m a.val.2) → R))
local instance unipotentRightRect_measAdd (a : UpperPair r) :
    MeasurableAdd₂ (Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) R) :=
  inferInstanceAs (MeasurableAdd₂ (Fin (m a.val.1) → Fin (m a.val.2) → R))
variable (μ : ∀ a : UpperPair r, Measure (Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) R))
    [∀ a, SigmaFinite (μ a)] [∀ a, (μ a).IsAddHaarMeasure]
theorem unipotentRightCoordinates_preserving (g : blockUnipotent m R) :
    MeasurePreserving (unipotentRightCoordinates g) (Measure.pi μ) (Measure.pi μ) := by
  have hm : Continuous (unipotentRightCoordinates g) :=
    (unipotentToCoordinates_continuous m R).comp
      ((unipotentFromCoordinates_continuous m R).mul continuous_const)
  exact triangular_translation_preserving μ separation _ hm.measurable
    (unipotentRightCoordinates_update g) (unipotentRightCoordinates_fibre g)
instance unipotentHaar_rightInvariant : (unipotentHaar m R μ).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have he : Measurable (fun x : UnipotentCoordinates m R => unipotentCoordinatesHomeomorph m R x) :=
      (unipotentCoordinatesHomeomorph m R).continuous.measurable
    have ht := (unipotentRightCoordinates_preserving m R μ g).measurable
    have hg : Measurable (fun x : blockUnipotent m R => x*g) := continuous_mul_const g |>.measurable
    unfold unipotentHaar
    rw [Measure.map_map hg he]
    have heq : (fun x : blockUnipotent m R => x*g) ∘
        (fun x : UnipotentCoordinates m R => unipotentCoordinatesHomeomorph m R x) =
        (fun x : UnipotentCoordinates m R => unipotentCoordinatesHomeomorph m R x) ∘
          unipotentRightCoordinates g := by
      funext x
      exact ((unipotentCoordinatesEquiv m R).right_inv (unipotentFromCoordinates m R x*g)).symm
    rw [heq,←Measure.map_map he ht,(unipotentRightCoordinates_preserving m R μ g).map_eq]
end
end Matrices
