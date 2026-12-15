module

public import Matrices.AdelicAdditiveJacobian
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Group.Units

@[expose] public section

namespace Matrices
open Set MeasureTheory
open scoped ENNReal
noncomputable section

variable {F : Type*} [CommRing F] [TopologicalSpace F] [IsTopologicalRing F]
    [SecondCountableTopology F] [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] (O : Set F) (hO : ν O = 1)

def scalarAddEquiv (c : Fˣ) : F ≃+ F where
  toFun x := c.val*x
  invFun x := c.inv*x
  left_inv x := by dsimp; simp [← mul_assoc]
  right_inv x := by dsimp; simp [← mul_assoc]
  map_add' _ _ := mul_add ..

omit [SecondCountableTopology F] [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F] in
 theorem scalarAddEquiv_continuous (c : Fˣ) : Continuous (scalarAddEquiv c) :=
  continuous_const.mul continuous_id

def scalarImageVolume (c : Fˣ) : ℝ≥0∞ := ν (scalarAddEquiv c '' O)

include hO

 theorem scalarImageVolume_scale (c : Fˣ) (S : Set F) :
    ν (scalarAddEquiv c '' S) = scalarImageVolume ν O c * ν S :=
  additive_image_scale ν hO (scalarAddEquiv c) (scalarAddEquiv_continuous c)
    (scalarAddEquiv_continuous c⁻¹) S

omit [TopologicalSpace F] [IsTopologicalRing F] [SecondCountableTopology F]
    [LocallyCompactSpace F] [BorelSpace F] [ν.IsAddHaarMeasure] in
 theorem scalarImageVolume_one : scalarImageVolume ν O (1 : Fˣ) = 1 := by
  have he : ⇑(scalarAddEquiv (1 : Fˣ)) = id := by funext x; exact one_mul x
  rw [scalarImageVolume,he,image_id,hO]

 theorem scalarImageVolume_mul (c d : Fˣ) :
    scalarImageVolume ν O (c*d) = scalarImageVolume ν O c * scalarImageVolume ν O d := by
  have he : ⇑(scalarAddEquiv (c*d)) = scalarAddEquiv c ∘ scalarAddEquiv d := by
    funext x
    exact mul_assoc c.val d.val x
  rw [scalarImageVolume,he,image_comp,scalarImageVolume_scale ν O hO]
  rfl

 theorem scalarImageVolume_ne_zero (c : Fˣ) : scalarImageVolume ν O c ≠ 0 := by
  intro h
  have hh := scalarImageVolume_mul ν O hO c c⁻¹
  rw [mul_inv_cancel,scalarImageVolume_one ν O hO,h,zero_mul] at hh
  exact one_ne_zero hh

 theorem scalarImageVolume_ne_top (c : Fˣ) : scalarImageVolume ν O c ≠ ∞ := by
  intro h
  have hh := scalarImageVolume_mul ν O hO c c⁻¹
  rw [mul_inv_cancel,scalarImageVolume_one ν O hO,h,
    ENNReal.top_mul (scalarImageVolume_ne_zero ν O hO _)] at hh
  exact ENNReal.one_ne_top hh

def localScalarModule : Fˣ →* ℝ where
  toFun c := (scalarImageVolume ν O c).toReal
  map_one' := by rw [scalarImageVolume_one ν O hO,ENNReal.toReal_one]
  map_mul' c d := by rw [scalarImageVolume_mul ν O hO,ENNReal.toReal_mul]

 theorem localScalarModule_pos (c : Fˣ) : 0 < localScalarModule ν O hO c :=
  ENNReal.toReal_pos (scalarImageVolume_ne_zero ν O hO c) (scalarImageVolume_ne_top ν O hO c)

 theorem localScalarModule_scale (c : Fˣ) (S : Set F) :
    ν (scalarAddEquiv c '' S) = ENNReal.ofReal (localScalarModule ν O hO c) * ν S := by
  rw [scalarImageVolume_scale ν O hO,localScalarModule,MonoidHom.coe_mk,OneHom.coe_mk,
    ENNReal.ofReal_toReal (scalarImageVolume_ne_top ν O hO c)]

end
end Matrices
