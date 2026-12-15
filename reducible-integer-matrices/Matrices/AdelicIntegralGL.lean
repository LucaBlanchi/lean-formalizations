module

public import Matrices.AdelicIntegralCompact
public import Matrices.CompactOpenUnits
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Group.Matrix

@[expose] public section

namespace Matrices
open IsDedekindDomain NumberField
noncomputable section

instance finiteAdeles_t2 (K : Type*) [Field K] [NumberField K] :
    T2Space (FiniteAdeleRing (𝓞 K) K) := by
  unfold FiniteAdeleRing
  apply RestrictedProduct.instT2Space

def IntegralFiniteGL (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Subgroup (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K))ˣ :=
  ((integralMatrixMap K n).range.toSubmonoid).units

theorem integralFiniteGL_compact_open (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    IsCompact (IntegralFiniteGL K n : Set (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K))ˣ) ∧
      IsOpen (IntegralFiniteGL K n : Set (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K))ˣ) := by
  exact compact_open_units ((integralMatrixMap K n).range.toSubmonoid)
    (integralMatrixMap_compact_range K n) (integralMatrixMap_openEmbedding K n).isOpen_range

end
end Matrices

namespace Matrices
open IsDedekindDomain NumberField TopologicalSpace MeasureTheory
noncomputable section

abbrev FiniteAdelicGL (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K))ˣ

instance finiteAdelicGL_measurable (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    MeasurableSpace (FiniteAdelicGL K n) := borel (FiniteAdelicGL K n)

instance finiteAdelicGL_borel (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    BorelSpace (FiniteAdelicGL K n) := ⟨rfl⟩

def integralFinitePositive (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    PositiveCompacts (FiniteAdelicGL K n) where
  carrier := IntegralFiniteGL K n
  isCompact' := (integralFiniteGL_compact_open K n).1
  interior_nonempty' := by
    rw [(integralFiniteGL_compact_open K n).2.interior_eq]
    exact ⟨1,(IntegralFiniteGL K n).one_mem⟩

def finiteAdelicHaar (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Measure (FiniteAdelicGL K n) := Measure.haarMeasure (integralFinitePositive K n)

theorem finiteAdelicHaar_integral (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    finiteAdelicHaar K n (IntegralFiniteGL K n) = 1 :=
  Measure.haarMeasure_self

end
end Matrices
