module

public import Matrices.AdelicUnipotentIntegration
public import Matrices.AdelicRectPrincipal
public import Matrices.BlockUnipotentDiagonal

@[expose] public section
namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
variable (K : Type*) [Field K] [NumberField K] {r : ℕ} (m : Fin r → ℕ)
local instance diagonalUnipotentCoordinates_borel :
    BorelSpace (UnipotentCoordinates m (AdeleRing (𝓞 K) K)) :=
  inferInstanceAs (BorelSpace (∀ a : UpperPair r,
    Fin (m a.val.1) → Fin (m a.val.2) → AdeleRing (𝓞 K) K))
def adelicUnipotentDiagonal (d : Prescribed.BlockGL m K) :
    blockUnipotent m (AdeleRing (𝓞 K) K) → blockUnipotent m (AdeleRing (𝓞 K) K) :=
  unipotentDiagonalConj m (fun i => principalGLMap (𝓞 K) K (m i) (d i))
theorem adelicUnipotentDiagonal_preserving (d : Prescribed.BlockGL m K) :
    MeasurePreserving (adelicUnipotentDiagonal K m d) (adelicUnipotentHaar K m) (adelicUnipotentHaar K m) := by
  let ν := Measure.pi (fun a : UpperPair r => rectHaar K (m a.val.1) (m a.val.2))
  let e := unipotentCoordinatesHomeomorph m (AdeleRing (𝓞 K) K)
  let T (x : UnipotentCoordinates m (AdeleRing (𝓞 K) K)) : UnipotentCoordinates m (AdeleRing (𝓞 K) K) :=
    fun a => (principalGLMap (𝓞 K) K (m a.val.1) (d a.val.1)).inv * x a *
      (principalGLMap (𝓞 K) K (m a.val.2) (d a.val.2)).val
  have hT : MeasurePreserving T ν ν := by
    exact measurePreserving_pi
      (fun a : UpperPair r => rectHaar K (m a.val.1) (m a.val.2))
      (fun a : UpperPair r => rectHaar K (m a.val.1) (m a.val.2))
      (fun a => by simpa only [map_inv] using rect_principal_transport (d a.val.1)⁻¹ (d a.val.2))
  have he : MeasurePreserving e ν (adelicUnipotentHaar K m) := ⟨e.continuous.measurable,rfl⟩
  have hb : MeasurePreserving e.symm (adelicUnipotentHaar K m) ν :=
    MeasurePreserving.symm e.toMeasurableEquiv he
  exact he.comp (hT.comp hb)

theorem adelicUnipotentDiagonal_actual (d : Prescribed.BlockGL m K)
    (u : blockUnipotent m (AdeleRing (𝓞 K) K)) :
    (adelicUnipotentDiagonal K m d u).val =
      (Prescribed.blockGL m (fun i => principalGLMap (𝓞 K) K (m i) (d i)))⁻¹ * u.val *
        Prescribed.blockGL m (fun i => principalGLMap (𝓞 K) K (m i) (d i)) :=
  unipotentDiagonalConj_actual m _ u
end
end Matrices
