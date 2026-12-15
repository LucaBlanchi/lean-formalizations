module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.Topology.Algebra.Valued.LocallyCompact
public import Mathlib.Topology.UniformSpace.Separation
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

namespace Matrices
open NumberField

/-- Hausdorffness for the adele ring of any number field. -/
theorem number_field_adele_t2 (K : Type*) [Field K] [NumberField K] :
    T2Space (AdeleRing (𝓞 K) K) := by
  have hi : T2Space (InfiniteAdeleRing K) := by
    unfold InfiniteAdeleRing
    apply Pi.t2Space
  have hf : T2Space (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) := by
    unfold IsDedekindDomain.FiniteAdeleRing
    apply RestrictedProduct.instT2Space
  unfold AdeleRing
  exact Prod.t2Space

/-- The rational adele ring is Hausdorff in its original ring-of-integers model. -/
theorem rational_adele_t2 : T2Space (AdeleRing ℤ ℚ) := by
  have hi : T2Space (InfiniteAdeleRing ℚ) := by
    unfold InfiniteAdeleRing
    apply Pi.t2Space
  have hf : T2Space (IsDedekindDomain.FiniteAdeleRing ℤ ℚ) := by
    unfold IsDedekindDomain.FiniteAdeleRing
    apply RestrictedProduct.instT2Space
  unfold AdeleRing
  exact Prod.t2Space

end Matrices
