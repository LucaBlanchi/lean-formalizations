module

public import Matrices.LocalMultiplicativeHaar
public import Matrices.LocalUnitMass

@[expose] public section

namespace Matrices
open Set MeasureTheory Topology
open scoped ENNReal
noncomputable section

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [T2Space F] [SecondCountableTopology F] [LocallyCompactSpace F]
    [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure]
    (O : Subring F) (hO : ν (O : Set F) = 1) (ho : IsOpen (O : Set F))

local instance scalarCompactUnits_borel : BorelSpace Fˣ :=
  units_borel_of_inducing _ Units.isEmbedding_val₀.isInducing

omit [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F]
    [SecondCountableTopology F] [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F] in
 theorem subringUnit_images :
    Units.val '' (O.toSubmonoid.units : Set Fˣ) =
      (Subtype.val : O → F) '' {x : O | IsUnit x} := by
  ext x
  constructor
  · rintro ⟨c,hc,rfl⟩
    let u : Oˣ := ⟨⟨c.val,hc.1⟩,⟨c.inv,hc.2⟩,by apply Subtype.ext;exact c.val_inv,
      by apply Subtype.ext;exact c.inv_val⟩
    exact ⟨u.val,u.isUnit,rfl⟩
  · rintro ⟨z,⟨u,hu⟩,rfl⟩
    let c := Units.map O.subtype.toMonoidHom u
    refine ⟨c,⟨u.val.property,u.inv.property⟩,?_⟩
    exact congrArg Subtype.val hu

include ho in
 theorem localUnitWeighted_compact :
    localUnitWeighted ν O hO (O.toSubmonoid.units : Set Fˣ) =
      (ν.comap (Subtype.val : O → F)) {x : O | IsUnit x} := by
  have hk : MeasurableSet (O.toSubmonoid.units : Set Fˣ) := (Submonoid.isOpen_units ho).measurableSet
  have hj : MeasurableEmbedding (Units.val : Fˣ → F) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.measurableEmbedding
  have hOe : MeasurableEmbedding (Subtype.val : O → F) := MeasurableEmbedding.subtype_coe ho.measurableSet
  have hw : ∀ u ∈ (O.toSubmonoid.units : Set Fˣ), ENNReal.ofReal (localUnitWeight ν O hO u) = 1 := by
    intro u hu
    rw [localUnitWeight,localScalarModule_integralUnit ν O hO u hu]
    norm_num
  rw [localUnitWeighted,withDensity_apply _ hk]
  calc
    ∫⁻ u in (O.toSubmonoid.units : Set Fˣ), ENNReal.ofReal (localUnitWeight ν O hO u)
        ∂localUnitAdditive ν = ∫⁻ _ in (O.toSubmonoid.units : Set Fˣ), 1 ∂localUnitAdditive ν :=
      setLIntegral_congr_fun hk hw
    _ = _ := by
      rw [setLIntegral_one,localUnitAdditive,hj.comap_apply,hOe.comap_apply,subringUnit_images O]

end
end Matrices
