module

public import Matrices.BlockUnipotentProduct
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Matrices.TriangularTranslationMeasure

@[expose] public section

namespace Matrices
open Matrix MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
variable {r : ℕ} (m : Fin r → ℕ) (R : Type*) [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R]

instance blockUnipotent_measurable : MeasurableSpace (blockUnipotent m R) := borel _
instance blockUnipotent_borel : BorelSpace (blockUnipotent m R) := ⟨rfl⟩

local instance unipotentRect_borel (a : UpperPair r) :
    BorelSpace (Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) R) :=
  inferInstanceAs (BorelSpace (Fin (m a.val.1) → Fin (m a.val.2) → R))
local instance unipotentRect_second (a : UpperPair r) :
    SecondCountableTopology (Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) R) :=
  inferInstanceAs (SecondCountableTopology (Fin (m a.val.1) → Fin (m a.val.2) → R))
local instance unipotentCoordinates_borel : BorelSpace (UnipotentCoordinates m R) :=
  inferInstanceAs (BorelSpace (∀ a : UpperPair r, Fin (m a.val.1) → Fin (m a.val.2) → R))
local instance unipotentRect_measAdd (a : UpperPair r) :
    MeasurableAdd₂ (Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) R) :=
  inferInstanceAs (MeasurableAdd₂ (Fin (m a.val.1) → Fin (m a.val.2) → R))

variable (μ : ∀ a : UpperPair r,
  Measure (Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) R))
  [∀ a, SigmaFinite (μ a)] [∀ a, (μ a).IsAddHaarMeasure]

 theorem unipotentLeftCoordinates_preserving (g : blockUnipotent m R) :
    MeasurePreserving (unipotentLeftCoordinates g) (Measure.pi μ) (Measure.pi μ) := by
  have hm : Continuous (unipotentLeftCoordinates g) :=
    (unipotentToCoordinates_continuous m R).comp
      (continuous_const.mul (unipotentFromCoordinates_continuous m R))
  exact triangular_translation_preserving μ separation _ hm.measurable
    (fun i j hji hij x y => by
      simpa only [Function.update] using unipotentLeftCoordinates_update g i j hji hij x y)
    (fun i x => by simpa only [Function.update] using unipotentLeftCoordinates_fibre g i x)

def unipotentHaar : Measure (blockUnipotent m R) :=
  Measure.map (unipotentCoordinatesHomeomorph m R) (Measure.pi μ)

instance unipotentHaar_leftInvariant : (unipotentHaar m R μ).IsMulLeftInvariant where
  map_mul_left_eq_self g := by
    have he : Measurable (fun x : UnipotentCoordinates m R => unipotentCoordinatesHomeomorph m R x) :=
      (unipotentCoordinatesHomeomorph m R).continuous.measurable
    have ht : Measurable (unipotentLeftCoordinates g) :=
      (unipotentLeftCoordinates_preserving m R μ g).measurable
    have hg : Measurable (fun x : blockUnipotent m R => g*x) := continuous_const_mul g |>.measurable
    unfold unipotentHaar
    rw [Measure.map_map hg he]
    have heq : (fun x : blockUnipotent m R => g*x) ∘
        (fun x : UnipotentCoordinates m R => unipotentCoordinatesHomeomorph m R x) =
        (fun x : UnipotentCoordinates m R => unipotentCoordinatesHomeomorph m R x) ∘
          unipotentLeftCoordinates g := by
      funext x
      exact ((unipotentCoordinatesEquiv m R).right_inv (g*unipotentFromCoordinates m R x)).symm
    rw [heq,←Measure.map_map he ht,(unipotentLeftCoordinates_preserving m R μ g).map_eq]

instance unipotentHaar_haar : (unipotentHaar m R μ).IsHaarMeasure where
  toIsMulLeftInvariant := unipotentHaar_leftInvariant m R μ
  toIsFiniteMeasureOnCompacts :=
    Measure.IsFiniteMeasureOnCompacts.map (Measure.pi μ) (unipotentCoordinatesHomeomorph m R)
  toIsOpenPosMeasure := (unipotentCoordinatesHomeomorph m R).continuous.isOpenPosMeasure_map
    (unipotentCoordinatesHomeomorph m R).surjective

end
end Matrices
