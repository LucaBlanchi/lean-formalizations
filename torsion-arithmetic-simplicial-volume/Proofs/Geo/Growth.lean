module

public import Proofs.Geo.Combination

/-! A two-sided bound uniform over product covers. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Stable

open Degree Profile Spectrum

variable {ι : Type*} {F : Family ι m} {a : ℤ} {b C : ℝ}

def ProductDegrees (F : Family ι m) (P : (I → ℕ) → ι) :=
  ∀ d, F.degree (P d) = scale d

def ProductRank (F : Family ι m) (P : (I → ℕ) → ι) (D : I → ℕ) :=
  ∀ (d : I → ℕ) (p : ℕ), ∀ [Fact p.Prime],
    Detects ⊥ (castTo (ZMod p) (F.cycle (P d))) ∧
    ∃ j ≤ m+1, growth D d p ≤ Module.finrank (ZMod p)
      (Cohomology (ZMod p) (F.space (P d)) j)

def ProductCycles (F : Family ι m) (P : (I → ℕ) → ι) (D : I → ℕ) (C : ℝ) :=
  ∀ (d : I → ℕ) (p : Nat.Primes), ∃ y,
    Multiple (F.cycle (P d)) y (omitDegree D p : ℤ) ∧ mass y ≤ C * growth D d p

def Transfer (F : Family ι m) (P : (I → ℕ) → ι) :=
  ∀ i, ∃ d k, F.degree (P d) = k * F.degree i ∧
    ∀ x, Degree.Represents (F.cycle i) x →
      ∃ y, Degree.Represents (F.cycle (P d)) y ∧ mass y ≤ (k:ℝ) * mass x

variable {P : (I → ℕ) → ι} {D : I → ℕ}

lemma rank_lower (v : ProductRank F P D) (d : I → ℕ) (p : Nat.Primes) :
    (growth D d p:ℝ) ≤ basedMass ⊥ (F.cycle (P d)) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨g,j,h,b⟩ := v d p
  have t := (F.generator (P d)).1
  exact (Nat.cast_le.mpr (b.trans (field_bound t g h))).trans (support_integral t)

lemma order_growth (v : ProductRank F P D) (c : 0 ≤ C) (u : ProductCycles F P D C) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : I → ℕ, ∃ p : Nat.Primes,
      (∀ q : Nat.Primes, growth D d q ≤ growth D d p) ∧
      (growth D d p:ℝ) ≤ basedMass ⊥ (F.cycle (P d)) ∧
      basedMass ⊥ (F.cycle (P d)) ≤ K * growth D d p := by
  obtain ⟨S,a,t⟩ := bezout D
  let b := ∑ p ∈ S, ‖a p‖
  refine ⟨max 1 (b*C),lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun d => ?_⟩
  obtain ⟨p,h⟩ := largest D d
  choose y g l using u d
  refine ⟨p,h,rank_lower v d p,?_⟩
  apply (combine_cost a y t g (b:=C*growth D d p) (fun q =>
    (l q).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h q)) c))).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)

end Stable

end CapVolume
