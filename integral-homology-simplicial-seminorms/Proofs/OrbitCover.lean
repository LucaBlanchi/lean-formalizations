module

public import Proofs.Orbit
public import Proofs.EHMaps
public import Proofs.Cover

@[expose] public section

namespace ZeroSeminorm
namespace Orbit

noncomputable section

open Chain
universe u v
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] {n : ℕ}

def toOrbit (G : Type*) [Group G] {X : Type*} [MulAction G X] (a : X) (n : ℕ) :
    EH (bd G X n) →L[ℝ] EH (Bar.bd G n) :=
  restrictEHL (Bar.bd G n) (bd G X n) (incl a n) (incl a (n+1)) (fun t => (bd_incl a t).symm)

theorem orbit_injective (a : X) (p : X → G) (hp : ∀ g : G, ∀ x, p (g • x) = g * p x)
    (n : ℕ) : Function.Injective (toOrbit G a n) := by
  refine restrict_injective (Bar.bd G n) (bd G X n) (incl a n) (incl a (n+1))
    (fun t => (bd_incl a t).symm) (toG p hp n) (toG p hp (n+1)) (bd_toG p hp)
      (prism p hp a n) ?_
  intro t
  rw [← bd_prism p hp a,bd_bd]

/-- The orbit restriction retains all the independent zero-seminorm classes.
Only equivariance of p is required, not the retraction identity. -/
theorem orbit_cover (a : X) (p : X → G) (hp : ∀ g : G, ∀ x, p (g • x) = g * p x)
    (n : ℕ) (d : CoverData (bd G X n)) : Large (Bar.HBound G n) :=
  (large_iff _ _ _).mpr (d.continuum.transfer (toOrbit G a n) (orbit_injective a p hp n))

end
end Orbit
end ZeroSeminorm
