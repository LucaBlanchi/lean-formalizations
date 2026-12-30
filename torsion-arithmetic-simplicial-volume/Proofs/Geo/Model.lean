module

public import Proofs.Geo.Obstruction

/-! Simultaneous prescription from homology and small integral cycles. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Degree

open Profile

def minimumTerms (n : ℕ) := if 0 < n ∧ n % 2 = 0 then 2 else 1

def specialCase (n p k : ℕ) := p = 2 ∧ k = 1 ∧ (n = 5 ∨ n = 7 ∨ n = 9)

def prescribedCost (n p k : ℕ) :=
  if specialCase n p k then 3 else minimumTerms n * p^k

/-- Input data at one exceptional prime. Only the displayed split part of integral
cohomology needs to be recorded. -/
def LocalData (z : Chains ℤ X m) (p k : ℕ) (R : ℝ) :=
  0 < k ∧ Precision p z ∧
  (∃ (B r : ℕ → ℕ) (t : ∀ i, Fin (r i) → ℕ) (ε : ℕ), Reading p X m B r t ∧
    max 1 R * prescribedCost m p k ≤ (freeCount B m ε : ℝ) +
      deepCount (exponents r t m ε) (k-1)) ∧
  (if specialCase m p k then
    NoSingle p z ∧ ∃ (i j : X _⦋m⦌) (a : ℤ),
      ¬(p:ℤ) ∣ a ∧ Multiple z (twoTerm p i j) ((p:ℤ)*a)
  else
    ∃ (y : Chains ℤ X m) (a : ℤ),
      ¬(p:ℤ) ∣ a ∧ Multiple z y ((p:ℤ)^k*a) ∧ y.support.card ≤ minimumTerms m)

/-- A single cycle suffices to control all the other primes. -/
def Away (z : Chains ℤ X m) (S : Finset ℕ) :=
  ∃ (y : Chains ℤ X m) (a : ℤ), Multiple z y a ∧ y.support.card ≤ minimumTerms m ∧
    a ≠ 0 ∧ ∀ q : ℕ, q.Prime → q ∉ S → ¬(q:ℤ) ∣ a

lemma terms (X : SSet.{u}) (m : ℕ) :
    Profile.multiplicity (⊥ : X.Subcomplex) m = minimumTerms m := by
  simp [Profile.multiplicity,minimumTerms]

lemma decreasing (T : J → ℕ) (k : ℕ) : deepCount T k ≤ deepCount T 0 := by
  apply card_le_card
  intro i h
  exact mem_filter.mpr ⟨mem_univ _,(Nat.zero_le k).trans_lt (mem_filter.mp h).2⟩

variable {z : Chains ℤ X (m+1)}

lemma local_prescription {R : ℝ} (g : Generator z) (u : LocalData z p k R) :
    basedMass ⊥ (castTo ℚ_[p] z) = prescribedCost (m+1) p k ∧
    (supportVolume (ZMod p) z:ℝ) ≤ basedMass ⊥ (castTo ℤ_[p] z) ∧
    R * prescribedCost (m+1) p k ≤ (supportVolume (ZMod p) z:ℝ) := by
  obtain ⟨hk,v,⟨B,r,t,ε,h,b⟩,s⟩ := u
  have a : (prescribedCost (m+1) p k:ℝ) ≤ (freeCount B (m+1) ε:ℝ) +
      deepCount (exponents r t (m+1) ε) (k-1) := by
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)).trans b
  have f := (Nat.add_le_add_left (decreasing (exponents r t (m+1) ε) (k-1)) _).trans (depth_support g v h ε)
  refine ⟨?_,lower_integral g,?_⟩
  · rw [prescribedCost]
    split at s
    · rename_i e
      obtain ⟨o,i,j,a',d,w⟩ := s
      rw [ite_eq_left e]
      rw [prescribedCost,ite_eq_left e] at a
      have l : 3 ≤ supportVolume (ZMod p) z := (show 3 ≤ freeCount B (m+1) ε + deepCount (exponents r t (m+1) ε) (k-1) by exact_mod_cast a).trans f
      have q : p+1 = 3 := by rw [e.1]
      rw [two_term g v o (q.le.trans l) w d]
      exact_mod_cast q
    rename_i e
    obtain ⟨y,a',d,w,l⟩ := s
    rw [ite_eq_right e]
    rw [prescribedCost,ite_eq_right e,←terms X] at a
    rw [←terms X] at l ⊢
    rw [(prescribed g v h ε hk w d l (by exact_mod_cast a)).1]
    push_cast
    rfl
  · exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)).trans
      (b.trans (by exact_mod_cast f))

lemma all_primes (g : Generator z) (S : Finset ℕ) (k : ℕ → ℕ) (R : ℕ → ℝ)
    (u : Away z S) (v : ∀ p ∈ S, LocalData z p (k p) (R p)) :
    supportVolume ℚ z = minimumTerms (m+1) ∧
    ∀ p : ℕ, ∀ [Fact p.Prime],
      (p ∈ S →
        basedMass ⊥ (castTo ℚ_[p] z) = prescribedCost (m+1) p (k p) ∧
        (supportVolume (ZMod p) z:ℝ) ≤ basedMass ⊥ (castTo ℤ_[p] z) ∧
        R p * prescribedCost (m+1) p (k p) ≤ (supportVolume (ZMod p) z:ℝ)) ∧
      (p ∉ S → Agreement p z) := by
  obtain ⟨y,a,h,s,t,e⟩ := u
  rw [←terms X] at s
  constructor
  · rw [←terms X]
    exact le_antisymm ((h.card _ (inv_mul_cancel₀ (Int.cast_ne_zero.mpr t : (a:ℚ) ≠ 0))).trans s)
      (lower_count g)
  intro p _
  exact ⟨fun i => local_prescription g (v p i),fun j => (ordinary g h s (e p Fact.out j)).2⟩

end Degree

end CapVolume
