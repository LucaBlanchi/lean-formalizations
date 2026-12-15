module

public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Finite

@[expose] public section

namespace Matrices
open Matrix Filter
noncomputable section

variable {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)]
    (B : ∀ i, Subring (R i)) (n : ℕ) (𝓕 : Filter ι)

/-- Finite matrices commute with restricted products, including the ring structure. -/
def matrixRestrictedEquiv :
    Matrix (Fin n) (Fin n) (RestrictedProduct R (fun i => (B i : Set (R i))) 𝓕) ≃+*
      RestrictedProduct (fun i => Matrix (Fin n) (Fin n) (R i))
        (fun i => ((B i).matrix (n := Fin n) : Set (Matrix (Fin n) (Fin n) (R i)))) 𝓕 where
  toFun M := ⟨fun i => (RestrictedProduct.evalRingHom R i).mapMatrix M, by
    change ∀ᶠ i in 𝓕, ∀ j k, M j k i ∈ B i
    exact Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun k => (M j k).property⟩
  invFun M j k := ⟨fun i => M i j k, M.property.mono fun i hi => hi j k⟩
  left_inv M := by ext j k i; rfl
  right_inv M := by ext i j k; rfl
  map_add' M N := by
    ext i j k
    exact congrFun (congrFun (map_add (RestrictedProduct.evalRingHom R i).mapMatrix M N) j) k
  map_mul' M N := by
    ext i j k
    exact congrFun (congrFun (map_mul (RestrictedProduct.evalRingHom R i).mapMatrix M N) j) k

end
end Matrices
