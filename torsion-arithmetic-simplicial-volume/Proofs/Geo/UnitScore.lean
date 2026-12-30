module

public import Proofs.Geo.AlignedScore

/-! The aligned total coefficient of the external product is one. -/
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

lemma score_rules (e : m+n=d) : score (rules d m n) = 1 := by
  induction d generalizing m n with
  | zero =>
    obtain rfl : m = 0 := by omega
    obtain rfl : n = 0 := by omega
    have q : Aligned (initial 0 0) := by
      exact ⟨point _,point _⟩
    exact (score_unit _).trans (ite_eq_left q)
  | succ d ih =>
    change score (fill (modelEdge (rules d) m n)) = 1
    rw [modelEdge,edge,map_add,map_smul,map_add,map_smul]
    cases m with
    | zero =>
      obtain rfl : n = d+1 := by omega
      rw [diff_zero,map_zero,LinearMap.zero_apply,map_zero,map_zero,zero_add,pow_zero,one_smul,
        last_score]
      exact ih (by omega)
    | succ m =>
      rw [first_score _ (by omega),ih (by omega)]
      cases n with
      | zero => rw [diff_zero,map_zero,map_zero,map_zero,smul_zero,add_zero]
      | succ n => rw [next_score _ (by omega),smul_zero,add_zero]

end External

end CapVolume
