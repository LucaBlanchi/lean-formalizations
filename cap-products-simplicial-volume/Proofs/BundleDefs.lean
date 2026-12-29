module

public import Proofs.Cup

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

open CategoryTheory
variable {Y : SSet.{u}}

/-- A sequence of caps through exponent s, using one even-degree class.
Higher entries of the sequence are ignored. -/
structure Tower (X : SSet.{u}) (K : Type v) [Field K] (N D s : ℕ) where
  fits : s * D ≤ N
  positive : 0 < D
  even : D % 2 = 0
  a : cocycles K X D
  C : ∀ j : ℕ, homology K (⊥ : X.Subcomplex) (N - j * D)
  step : ∀ j < s, evalCap ⊥ (representative ⊥ (C j)) a (N - (j+1)*D) = (C (j+1)).val

namespace Tower

variable {N D s : ℕ}

/-- The injective part of Leray–Hirsch followed by duality. In homology
degree q, the classes obtained by capping the j-th class with the pullback
of a base cocycle are independent across the exponents 0 through s. -/
def Independent (T : Tower X K N D s) (f : X ⟶ Y) : Prop :=
  ∀ (q : ℕ) (I : Finset ℕ),
    (∀ j ∈ I, j ≤ s ∧ q ≤ N - j*D ∧ N - j*D - q ≤ N - s*D) →
    ∀ (b : (j : I) → cocycles K Y (N-j.val*D-q))
      (a : (j : I) → cocycles K X (N-j.val*D-q)),
    (∀ (j : I) x, (a j).val x = (b j).val (f.app _ x)) →
    (∑ j : I, evalCap ⊥ (representative ⊥ (T.C j.val)) (a j) q) = 0 →
    ∀ j : I, b j ∈ coboundaries K Y (N-j.val*D-q)

/-- Integration over the fibre expressed on one representative. -/
def Projects (T : Tower X K N D s) (f : X ⟶ Y)
    (β : homology K (⊥ : Y.Subcomplex) (N - s*D)) : Prop :=
  (relations K ⊥ (N - s*D)).mkQ
    (Finsupp.mapDomain (f.app _) (representative ⊥ (T.C s))) = β.val

end Tower

end
end CapVolume
