module

public import Matrices.LocalScalarVolume
public import Matrices.OpenKernelConstant
public import Matrices.CompactOpenUnits

@[expose] public section

namespace Matrices
open Set MeasureTheory
noncomputable section

variable {F : Type*} [CommRing F] [TopologicalSpace F] [IsTopologicalRing F]
    [SecondCountableTopology F] [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] (O : Subring F) (hO : ν (O : Set F) = 1)

omit [TopologicalSpace F] [IsTopologicalRing F] [SecondCountableTopology F]
    [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F] in
 theorem scalarAddEquiv_integralUnit (c : Fˣ) (hc : c ∈ O.toSubmonoid.units) :
    scalarAddEquiv c '' (O : Set F) = O := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact O.mul_mem hc.1 hy
  · intro hx
    refine ⟨c.inv*x,O.mul_mem hc.2 hx,?_⟩
    change c.val * (c.inv*x) = x
    rw [← mul_assoc,c.val_inv,one_mul]

 theorem localScalarModule_integralUnit (c : Fˣ) (hc : c ∈ O.toSubmonoid.units) :
    localScalarModule ν (O : Set F) hO c = 1 := by
  change (ν (scalarAddEquiv c '' (O : Set F))).toReal = 1
  rw [scalarAddEquiv_integralUnit O c hc,hO,ENNReal.toReal_one]

 theorem localScalarModule_continuous (ho : IsOpen (O : Set F)) :
    Continuous (localScalarModule ν (O : Set F) hO) :=
  (hom_locallyConstant_of_open_subgroup (localScalarModule ν (O : Set F) hO)
    O.toSubmonoid.units (Submonoid.isOpen_units ho)
      (localScalarModule_integralUnit ν O hO)).continuous

end
end Matrices
