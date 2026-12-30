module

public import Proofs.Geo.HomologyPair

/-! A homological Betti number supplies the required dual families. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace External

open Degree Profile Spectrum Stable CategoryTheory
variable {Y : SSet.{u}} {Z : SSet.{v}}

lemma of_rank (h : k ≤ Module.finrank (ZMod p) (homology (ZMod p) (⊥ : X.Subcomplex) d)) :
    Paired p X d k := by
  by_cases e : k = 0
  · subst k
    exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  let _ := Module.finite_of_finrank_pos ((Nat.pos_of_ne_zero e).trans_le h)
  let b := Module.finBasis (ZMod p) (homology (ZMod p) (⊥ : X.Subcomplex) d)
  let s := Fin.castLE h
  choose x u v using fun i => lift_class (b (s i))
  choose f a c r using fun i => realize (b.coord (s i))
  refine ⟨f,x,fun i => ⟨a i,c i,u i⟩,fun i j => ?_⟩
  rw [r i _ _ (u j) (v j),Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
  by_cases t : j=i
  · subst j;simp
  have g : s j ≠ s i := fun e => t (Fin.castLE_injective h e)
  rw [ite_eq_right g,ite_eq_right (Ne.symm t)]

end External

end CapVolume
