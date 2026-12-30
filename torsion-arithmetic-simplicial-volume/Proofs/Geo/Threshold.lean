module

public import Proofs.Geo.ModStep

/-! The two thresholds and the gap for actual fundamental-class volumes. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Degree

open Profile

open BoundaryMinors Spectrum

variable {z : Chains ℤ X (m+1)}

lemma compare_classes (dim : 2 ≤ m+1) (g : Generator z) :
    let V := supportVolume ℚ z
    let N := supportVolume (ZMod p) z
    (threshold (m+1) (V-1) < (p:ℤ) →
      V ≤ N ∧ (V:ℝ) ≤ basedMass ⊥ (castTo ℤ_[p] z) ∧ (V:ℝ) ≤ basedMass ⊥ (castTo ℚ_[p] z)) ∧
    (threshold (m+1) N < (p:ℤ) →
      V ≤ N ∧ basedMass ⊥ (castTo ℤ_[p] z) = (N:ℝ) ∧ basedMass ⊥ (castTo ℚ_[p] z) = (N:ℝ) ∧
      (∃ c : Chains ℤ_[p] X (m+1), Represents z c ∧ relMass ⊥ c = N) ∧
      (∃ c : Chains ℚ_[p] X (m+1), Represents z c ∧ relMass ⊥ c = N)) := by
  obtain ⟨w⟩ := generator_test g
  obtain ⟨l,h⟩ := parameters _ dim
  let V := supportVolume ℚ z
  let N := supportVolume (ZMod p) z
  constructor
  · intro t
    have d : D (slots (m+1)) (pairs (m+1)) (V-1) < (p:ℤ) := (threshold_le _ _).trans_lt t
    have a : V ≤ N := by
      by_contra v
      have b := (ascending l h).monotone (show N ≤ V-1 by omega)
      exact v (w.lift_minimum dim g (b.trans_lt d)).1
    have e : Lower (incidence X m) w.weight ℤ_[p] (V:ℝ) := Lower.weaken (w.reduction_bound (p:=p) g) (show (V:ℝ) ≤ N by exact_mod_cast a)
    have j := size_lower l h (V-1)
    have f : V ≤ p := by omega
    exact ⟨a,w.lower g.1 (flat g) e,w.lower g.1 (flat g) (rational_lower e (by exact_mod_cast f))⟩
  intro t
  obtain ⟨e,a,d⟩ := w.lift_minimum dim g ((threshold_le _ _).trans_lt t)
  obtain ⟨i,j⟩ := w.optimum g.1 (flat g) a
  obtain ⟨x,y⟩ := w.optimum g.1 (flat g) d
  exact ⟨e,i,x,j,y⟩

lemma gap_classes (dim : 2 ≤ m+1) (g : Generator z)
    (t : threshold (m+1) (supportVolume (ZMod p) z) < (p:ℤ)^(k+1)) :
    let N := supportVolume (ZMod p) z
    let a := (N:ℝ)+(p:ℝ)^(-(k:ℤ))
    (∃ c : Chains ℤ_[p] X (m+1), Represents z c ∧ c.support.card = N) ∨
    (a ≤ basedMass ⊥ (castTo ℤ_[p] z) ∧
      (a ≤ p → a ≤ basedMass ⊥ (castTo ℚ_[p] z))) := by
  obtain ⟨w⟩ := generator_test g
  obtain ⟨l,h⟩ := parameters _ dim
  have b : Boundary (slots (m+1)) (pairs (m+1)) (incidence X m) :=
    alternating_bound _ (fun x i => CapVolume.face i x)
  rcases gap_of_units l h b (w.units g) ((threshold_le _ _).trans_lt t) with e|e
  · obtain ⟨I,_,s,x,d,v⟩ := e
    have q := (w.criterion (flat g) s x).mp v
    refine .inl ⟨_,q,le_antisymm ((pack_count _ _).trans_eq d) ?_⟩
    refine (support_le (q.map PadicInt.toZMod)).trans (card_le_card ?_)
    intro i hi
    by_contra r
    exact Finsupp.mem_support_iff.mp hi (by simp [Finsupp.notMem_support_iff.mp r])
  exact .inr ⟨w.lower g.1 (flat g) e,fun a => w.lower g.1 (flat g) (rational_lower e a)⟩

end Degree

end CapVolume
