module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section

namespace Matrices
open Set Filter
open scoped Topology

 theorem hom_locallyConstant_of_open_subgroup {G M : Type*} [Group G] [Monoid M]
    [TopologicalSpace G] [IsTopologicalGroup G] (f : G →* M)
    (U : Subgroup G) (hU : IsOpen (U : Set G)) (hf : ∀ u ∈ U, f u = 1) :
    IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq f).mpr
  intro x
  have hn : {y : G | x⁻¹*y ∈ U} ∈ 𝓝 x :=
    (hU.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
  filter_upwards [hn] with y hy
  calc
    f y = f (x*(x⁻¹*y)) := by rw [mul_inv_cancel_left]
    _ = f x := by rw [map_mul,hf _ hy,mul_one]

end Matrices
