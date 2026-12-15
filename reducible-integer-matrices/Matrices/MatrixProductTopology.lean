module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace Matrices
open Matrix
noncomputable section

variable (R S : Type*) [CommRing R] [CommRing S]
    [TopologicalSpace R] [TopologicalSpace S] [IsTopologicalRing R] [IsTopologicalRing S]
    (n : ℕ)

def matrixProductRingEquiv : Matrix (Fin n) (Fin n) (R × S) ≃+*
    Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) S where
  toFun M := (M.map Prod.fst,M.map Prod.snd)
  invFun M := fun i j => (M.1 i j,M.2 i j)
  left_inv M := by ext i j <;> rfl
  right_inv M := by rfl
  map_mul' M N := by
    change ((RingHom.fst R S).mapMatrix (M*N),(RingHom.snd R S).mapMatrix (M*N)) = _
    rw [map_mul,map_mul]
    rfl
  map_add' M N := by ext <;> rfl

def matrixProductContinuousEquiv : Matrix (Fin n) (Fin n) (R × S) ≃ₜ*
    Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) S where
  __ := (matrixProductRingEquiv R S n).toMulEquiv
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_pi fun i => continuous_pi fun j =>
        continuous_fst.comp (continuous_apply_apply i j)
    · exact continuous_pi fun i => continuous_pi fun j =>
        continuous_snd.comp (continuous_apply_apply i j)
  continuous_invFun := by
    exact continuous_pi fun i => continuous_pi fun j =>
      ((continuous_apply_apply i j).comp continuous_fst).prodMk
        ((continuous_apply_apply i j).comp continuous_snd)

variable (M N : Type*) [Monoid M] [Monoid N] [TopologicalSpace M] [TopologicalSpace N]
    [ContinuousMul M] [ContinuousMul N]

def productUnitsContinuousEquiv : (M × N)ˣ ≃ₜ* Mˣ × Nˣ where
  __ := MulEquiv.prodUnits
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Units.continuous_iff.mpr
      constructor
      · exact continuous_fst.comp (Units.continuous_val (M := M × N))
      · exact continuous_fst.comp ((Units.continuous_val (M := M × N)).comp continuous_inv)
    · apply Units.continuous_iff.mpr
      constructor
      · exact continuous_snd.comp (Units.continuous_val (M := M × N))
      · exact continuous_snd.comp ((Units.continuous_val (M := M × N)).comp continuous_inv)
  continuous_invFun := by
    apply Units.continuous_iff.mpr
    constructor
    · exact (Units.continuous_val.comp continuous_fst).prodMk
        (Units.continuous_val.comp continuous_snd)
    · exact (Units.continuous_val.comp (continuous_inv.comp continuous_fst)).prodMk
        (Units.continuous_val.comp (continuous_inv.comp continuous_snd))

end
end Matrices
