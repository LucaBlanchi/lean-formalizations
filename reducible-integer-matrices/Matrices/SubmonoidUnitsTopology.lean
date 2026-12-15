module

public import Mathlib.Topology.Algebra.Group.Units

@[expose] public section

namespace Matrices
open Topology

variable {M : Type*} [Monoid M] [TopologicalSpace M]

def submonoidUnitsHomeomorph (S : Submonoid M) : S.units ≃ₜ* Sˣ where
  toMulEquiv := S.unitsEquivUnitsType
  continuous_toFun := Units.continuous_iff.mpr
    ⟨(Units.continuous_val.comp continuous_subtype_val).subtype_mk _,
      (Units.continuous_coe_inv.comp continuous_subtype_val).subtype_mk _⟩
  continuous_invFun := (continuous_subtype_val.units_map S.subtype).subtype_mk _

end Matrices
