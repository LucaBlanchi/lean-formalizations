module

public import Matrices.BlockUnipotentMeasure
public import Matrices.BlockUnipotentCell

@[expose] public section

namespace Matrices
open Matrix MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
variable {r : ℕ} (m : Fin r → ℕ) (R : Type*) [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R]
local instance unipotentVolumeRect_borel (a : UpperPair r) :
    BorelSpace (Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) R) :=
  inferInstanceAs (BorelSpace (Fin (m a.val.1) → Fin (m a.val.2) → R))

local instance unipotentVolumeCoordinates_borel : BorelSpace (UnipotentCoordinates m R) :=
  inferInstanceAs (BorelSpace (∀ a : UpperPair r, Fin (m a.val.1) → Fin (m a.val.2) → R))

omit [IsTopologicalRing R] in
 theorem unipotentCoordinateCell_measurable
    (D : ∀ a : UpperPair r, Set (Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) R))
    (hD : ∀ a, MeasurableSet (D a)) : MeasurableSet (unipotentCoordinateCell m D) := by
  rw [show unipotentCoordinateCell m D = ⋂ a,
      (fun g : blockUnipotent m R => unipotentToCoordinates m R g a) ⁻¹' D a by
    ext g;simp [unipotentCoordinateCell]]
  exact MeasurableSet.iInter (fun a => (hD a).preimage
    ((measurable_pi_apply a).comp (unipotentToCoordinates_continuous m R).measurable))

 theorem unipotentHaar_cell
    (μ : ∀ a : UpperPair r, Measure (Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) R))
    [∀ a, SigmaFinite (μ a)] [∀ a, (μ a).IsAddHaarMeasure]
    (D : ∀ a : UpperPair r, Set (Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) R))
    (hD : ∀ a, MeasurableSet (D a)) (hm : ∀ a, μ a (D a)=1) :
    unipotentHaar m R μ (unipotentCoordinateCell m D) = 1 := by
  have he : Measurable (fun x : UnipotentCoordinates m R => unipotentCoordinatesHomeomorph m R x) :=
    (unipotentCoordinatesHomeomorph m R).continuous.measurable
  rw [unipotentHaar,Measure.map_apply he (unipotentCoordinateCell_measurable m R D hD)]
  have hs : (fun x : UnipotentCoordinates m R => unipotentCoordinatesHomeomorph m R x) ⁻¹'
      unipotentCoordinateCell m D = pi univ D := by
    ext x
    change (∀ a, unipotentToCoordinates m R (unipotentFromCoordinates m R x) a ∈ D a) ↔ _
    rw [show unipotentToCoordinates m R (unipotentFromCoordinates m R x) = x from
      (unipotentCoordinatesEquiv m R).left_inv x]
    simp only [mem_pi,mem_univ,forall_const]
  rw [hs,Measure.pi_pi]
  simp only [hm,Finset.prod_const_one]

end
end Matrices
