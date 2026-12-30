module

public import Proofs.Geo.Model

/-! Integral mass and its comparison with support and coefficient change. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Stable

open Degree Profile Spectrum

abbrev mass (y : Chains ℤ X m) := relMass ⊥ y

lemma nonneg {K : Type*} [NormedCommRing K] (y : Chains K X m) : 0 ≤ relMass ⊥ y :=
  sum_nonneg fun _ _ => norm_nonneg _

lemma extended {K : Type*} [NormedCommRing K] {y : Chains K X m} {S : Finset (X _⦋m⦌)}
    (h : y.support ⊆ S) : relMass ⊥ y = ∑ i ∈ S, ‖y i‖ := by
  rw [empty_mass]
  exact sum_subset h (fun i _ g => by rw [Finsupp.notMem_support_iff.mp g,norm_zero])

lemma mass_zero (X : SSet.{u}) (d : ℕ) : mass (0 : Chains ℤ X d) = 0 := by
  simp [mass,empty_mass]

lemma mass_add (x y : Chains ℤ X m) : mass (x+y) ≤ mass x + mass y := by
  unfold mass
  rw [extended (Finsupp.support_add),extended (subset_union_left (s₂:=y.support)),
    extended (subset_union_right (s₁:=x.support)),←sum_add_distrib]
  exact sum_le_sum fun i _ => norm_add_le _ _

lemma mass_smul (a : ℤ) (x : Chains ℤ X m) : mass (a • x) = ‖a‖ * mass x := by
  rw [mass,extended (Finsupp.support_smul),mass,empty_mass,mul_sum]
  exact sum_congr rfl fun i _ => by rw [Finsupp.smul_apply,smul_eq_mul,norm_mul]

lemma mass_sum {ι : Type*} (S : Finset ι) (x : ι → Chains ℤ X m) :
    mass (∑ i ∈ S, x i) ≤ ∑ i ∈ S, mass (x i) := by
  induction S using Finset.induction_on with
  | empty => simp [mass_zero]
  | insert i S h ih =>
    rw [sum_insert h,sum_insert h]
    exact (mass_add _ _).trans (add_le_add le_rfl ih)

lemma card_mass (x : Chains ℤ X m) : (x.support.card:ℝ) ≤ mass x := by
  rw [mass,empty_mass]
  have e : (x.support.card:ℝ) = ∑ _ ∈ x.support, (1:ℝ) := by simp
  rw [e]
  apply sum_le_sum
  intro i h
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp h)

lemma mass_attain {z : Chains ℤ X m} {c : Chains ℤ X m} (h : Degree.Represents z c) :
    basedMass ⊥ z ≤ mass c := by
  have t : castTo ℤ z = z := by ext;simp [castTo]
  simpa only [t,mass] using upper h

lemma cast_self (z : Chains ℤ X m) : castTo ℤ z = z := by ext;simp [castTo]

lemma support_integral {z : Chains ℤ X m} (g : RelativeCycle ⊥ z) :
    (supportVolume R z:ℝ) ≤ basedMass ⊥ z := by
  nth_rw 2 [←cast_self z]
  apply lower g
  intro c h
  have r := support_le (h.map (Int.castRingHom R))
  refine (Nat.cast_le.mpr (r.trans (card_le_card ?_))).trans (card_mass c)
  simpa only [one_smul] using scale_support (1:R) c

end Stable

end CapVolume
