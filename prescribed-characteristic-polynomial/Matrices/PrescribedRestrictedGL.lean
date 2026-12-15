module

public import Matrices.PrescribedSmoothSum
public import Matrices.PrescribedArchPrincipal
public import Matrices.AdelicAdditivePrincipal

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [NumberField K] {n a : ℕ}
    (e : Fin n ≃ Fin a × FiniteIndex K)

def restrictedGL : GL (Fin a) K →* GL (Fin n) ℚ :=
  Units.map (show Matrix (Fin a) (Fin a) K →* Matrix (Fin n) (Fin n) ℚ from
    {toFun := restrictEntries (rationalCoords e) (rationalCoords e)
     map_one' := by
       apply Matrix.mulVec_injective
       funext x
       apply (rationalCoords e).injective
       rw [restrictEntries_mulVec,one_mulVec,one_mulVec]
     map_mul' := by
       intro g h
       apply Matrix.mulVec_injective
       funext x
       apply (rationalCoords e).injective
       rw [restrictEntries_mulVec,← mulVec_mulVec,← mulVec_mulVec,
         restrictEntries_mulVec,restrictEntries_mulVec]})

theorem restrictedGL_injective : Function.Injective (restrictedGL e) :=
  fun _ _ he => Units.ext (restrictEntries_injective (rationalCoords e) (rationalCoords e)
    (congrArg Units.val he))

theorem layerAction_principal (g : GL (Fin a) K) :
    layerAction e (principalGLMap (𝓞 K) K a g) = layerPrincipal n (restrictedGL e g) :=
  Prod.ext (Units.ext (archAction_principal (rationalCoords e) g))
    (Units.ext (finiteAction_principal e g))

theorem restrictedGL_commutes (g : GL (Fin a) K) (B : Matrix (Fin n) (Fin n) ℚ)
    (θ : K) (hb : ∀ x,rationalCoords e (B *ᵥ x) = θ • rationalCoords e x) :
    (restrictedGL e g).val * B = B * (restrictedGL e g).val := by
  apply Matrix.mulVec_injective
  funext x
  apply (rationalCoords e).injective
  change rationalCoords e ((restrictEntries (rationalCoords e) (rationalCoords e) g.val * B) *ᵥ x) =
    rationalCoords e ((B * restrictEntries (rationalCoords e) (rationalCoords e) g.val) *ᵥ x)
  rw [← mulVec_mulVec,← mulVec_mulVec,restrictEntries_mulVec,hb,hb,restrictEntries_mulVec,
    Matrix.mulVec_smul]

end
end Matrices.Prescribed
