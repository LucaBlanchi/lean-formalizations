module

public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

namespace Matrices
open Topology

/-- A compact open submonoid gives a compact open subgroup of the topological unit group. -/
theorem compact_open_units {M : Type*} [Monoid M] [TopologicalSpace M]
    [T1Space M] [ContinuousMul M] (S : Submonoid M)
    (hc : IsCompact (S : Set M)) (ho : IsOpen (S : Set M)) :
    IsCompact (S.units : Set Mˣ) ∧ IsOpen (S.units : Set Mˣ) :=
  ⟨Submonoid.units_isCompact hc, Submonoid.isOpen_units ho⟩

end Matrices
