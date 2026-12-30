module

public import Proofs.Geo.Exceptions

/-! Universal volume floors for a class with integral degree one. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Degree

open Profile

open Spectrum BoundaryMinors

variable {z : Chains ℤ X (m+1)}

lemma Test.one (w : Test z) {c : Chains R X (m+1)} (h : Represents z c) :
    w.apply R c = 1 := by
  have t := w.vanishes _ h.2
  rwa [map_sub,w.integral,w.unit,Int.cast_one,sub_eq_zero] at t

lemma lower_count [Nontrivial R] (g : Generator z) :
    Profile.multiplicity ⊥ (X:=X) (m+1) ≤ supportVolume R z := by
  obtain ⟨w⟩ := generator_test g
  obtain ⟨c,h,t⟩ := minimum (R:=R) g.1
  have a : c ≠ 0 := by
    intro e
    have r := w.one h
    rw [e,map_zero] at r
    exact zero_ne_one r
  have b := Finsupp.support_nonempty_iff.mpr a
  rw [←t,Profile.multiplicity]
  split
  · rename_i e
    have u := augmentation_zero c h.1 e.2.1 e.2.2
    obtain ⟨i,hi⟩ := b
    by_contra v
    have q : ∀ j : c.support, j = ⟨i,hi⟩ := by
      intro j
      apply Subtype.ext
      by_contra r
      have g := one_lt_card.mpr ⟨j.val,j.property,i,hi,r⟩
      omega
    rw [sum_eq_single_of_mem ⟨i,hi⟩ (mem_univ _) (fun j _ r => (r (q j)).elim)] at u
    exact Finsupp.mem_support_iff.mp hi u
  exact card_pos.mpr b

lemma lower_integral (g : Generator z) :
    (supportVolume (ZMod p) z:ℝ) ≤ basedMass ⊥ (castTo ℤ_[p] z) := by
  obtain ⟨w⟩ := generator_test g
  exact w.lower g.1 (flat g) (w.reduction_bound g)

lemma lower_field (g : Generator z) :
    (↑(min (supportVolume (ZMod p) z) p):ℝ) ≤ basedMass ⊥ (castTo ℚ_[p] z) := by
  obtain ⟨w⟩ := generator_test g
  have e : Lower (incidence X m) w.weight ℤ_[p] (↑(min (supportVolume (ZMod p) z) p):ℝ) :=
    Lower.weaken (w.reduction_bound g) (Nat.cast_le.mpr (min_le_left _ _))
  exact w.lower g.1 (flat g) (rational_lower e (Nat.cast_le.mpr (min_le_right _ _)))

lemma ordinary {a : ℤ} {y : Chains ℤ X (m+1)} (g : Generator z) (u : Multiple z y a)
    (s : y.support.card ≤ Profile.multiplicity ⊥ (X:=X) (m+1)) (h : ¬(p:ℤ) ∣ a) :
    supportVolume ℚ z = Profile.multiplicity ⊥ (X:=X) (m+1) ∧ Agreement p z := by
  let ν := Profile.multiplicity ⊥ (X:=X) (m+1)
  have f : ν ≤ p := by
    have t := (Fact.out : p.Prime).two_le
    unfold ν Profile.multiplicity
    split <;> omega
  have t : a ≠ 0 := fun r => h (by rw [r];exact dvd_zero _)
  have v := le_antisymm ((u.card _ (inv_mul_cancel₀ (Int.cast_ne_zero.mpr t : (a:ℚ) ≠ 0))).trans s)
    (lower_count g)
  obtain ⟨i,j,k⟩ := u.good h
  have e : supportVolume (ZMod p) z = ν := le_antisymm (i.trans s) (lower_count g)
  have l := lower_integral (p:=p) g
  have m' := lower_field (p:=p) g
  rw [e,min_eq_left f] at m'
  rw [e] at l
  exact ⟨v,e.trans v.symm,(le_antisymm (j.trans (Nat.cast_le.mpr s)) l).trans
    (congrArg Nat.cast v.symm),(le_antisymm (k.trans (Nat.cast_le.mpr s)) m').trans
    (congrArg Nat.cast v.symm)⟩

end Degree

end CapVolume
