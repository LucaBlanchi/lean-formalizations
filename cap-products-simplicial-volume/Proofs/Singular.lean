module

public import Proofs.Integral

@[expose] public section

open scoped Simplicial
open Finset Module
namespace CapVolume

noncomputable section

universe u v

theorem euler_le (K : Type v) [Field K] (X : SSet.{u}) (m : ℕ) :
    (euler K X m).natAbs ≤ max (bettiSum K X m 0) (bettiSum K X m 1) := by
  unfold euler
  omega

end
end CapVolume
